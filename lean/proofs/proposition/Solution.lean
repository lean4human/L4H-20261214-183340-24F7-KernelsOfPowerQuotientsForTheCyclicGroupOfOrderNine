import Target

/-- The values of an admissible bijection, determined by its values at 1, 2 and 3. -/
def kf (a b c : ZMod 9) (x : ZMod 9) : ZMod 9 :=
  if x = 0 then 0 else if x = 1 then a else if x = 2 then b else if x = 3 then c
  else if x = 4 then c + a else if x = 5 then c + b else if x = 6 then c + c
  else if x = 7 then c + (c + a) else c + (c + b)

/-- The relator set of the target, as a function of the bijection. -/
def relSet (k : ZMod 9 → ZMod 9) : Set (FreeGroup Bool) := { r |
  r = FreeGroup.of false ^ (9 : ℕ) ∨
    (∃ h : ZMod 9, (∃ h' : ZMod 9, h = 3 * h') ∧
      r = FreeGroup.of true * FreeGroup.of false ^ h.val * (FreeGroup.of true)⁻¹ *
        (FreeGroup.of false ^ (k h).val)⁻¹) ∨
    (∃ t : Fin 3,
      r = (FreeGroup.of false ^ ((t.val : ZMod 9) - k (t.val : ZMod 9)).val *
        FreeGroup.of true) ^ (3 : ℕ)) }

theorem kform (κ : ZMod 9 → ZMod 9)
    (h1 : ∀ h g : ZMod 9, (∃ h' : ZMod 9, h = 3 * h') → κ (h + g) = κ h + κ g) :
    ∀ x, κ x = kf (κ 1) (κ 2) (κ 3) x := by
  have h3 : ∀ g, κ (3 + g) = κ 3 + κ g := fun g => h1 3 g ⟨1, by decide⟩
  have h0 : κ 0 = 0 := by
    have := h1 0 0 ⟨0, by decide⟩
    simpa using this
  have e4 : κ 4 = κ 3 + κ 1 := h3 1
  have e5 : κ 5 = κ 3 + κ 2 := h3 2
  have e6 : κ 6 = κ 3 + κ 3 := h3 3
  have e7 : κ 7 = κ 3 + (κ 3 + κ 1) := by rw [← e4]; exact h3 4
  have e8 : κ 8 = κ 3 + (κ 3 + κ 2) := by rw [← e5]; exact h3 5
  have hx : ∀ x : ZMod 9, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨
      x = 7 ∨ x = 8 := by decide
  intro x
  rcases hx x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · rfl
  · rfl
  · rfl
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8

/-- Any hom killing the relators kills the corresponding powers of `u`. -/
theorem kill {G : Type} [Group G] (U Y : G) (k : ZMod 9 → ZMod 9)
    (h9 : U ^ 9 = 1)
    (hH : ∀ h' : ZMod 9, Y * U ^ (3 * h').val * Y⁻¹ * (U ^ (k (3 * h')).val)⁻¹ = 1)
    (hT : ∀ t : Fin 3, (U ^ ((t.val : ZMod 9) - k (t.val : ZMod 9)).val * Y) ^ 3 = 1)
    (g : ZMod 9) (hg : FreeGroup.of false ^ g.val ∈ Subgroup.normalClosure (relSet k)) :
    U ^ g.val = 1 := by
  let φ : FreeGroup Bool →* G := FreeGroup.lift (fun b => if b then Y else U)
  have hu : φ (FreeGroup.of false) = U := by simp [φ]
  have hy : φ (FreeGroup.of true) = Y := by simp [φ]
  have hle : Subgroup.normalClosure (relSet k) ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro r (rfl | ⟨h, ⟨h', rfl⟩, rfl⟩ | ⟨t, rfl⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, hu]; exact h9
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, map_pow, hu, hy]
      exact hH h'
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [map_mul, map_pow, hu, hy]
      exact hT t
  have := hle hg
  rw [MonoidHom.mem_ker, map_pow, hu] at this
  exact this

theorem u3mem (a b : ZMod 9) :
    FreeGroup.of false ^ 3 ∈ Subgroup.normalClosure (relSet (kf a b 6)) := by
  have m9 : FreeGroup.of false ^ 9 ∈ Subgroup.normalClosure (relSet (kf a b 6)) :=
    Subgroup.subset_normalClosure (Or.inl rfl)
  have mH : FreeGroup.of true * FreeGroup.of false ^ (3 : ZMod 9).val * (FreeGroup.of true)⁻¹ *
      (FreeGroup.of false ^ (kf a b 6 3).val)⁻¹ ∈ Subgroup.normalClosure (relSet (kf a b 6)) :=
    Subgroup.subset_normalClosure (Or.inr (Or.inl ⟨3, ⟨1, by decide⟩, rfl⟩))
  have mT : (FreeGroup.of false ^ (((0 : Fin 3).val : ZMod 9) -
      kf a b 6 ((0 : Fin 3).val : ZMod 9)).val * FreeGroup.of true) ^ (3 : ℕ) ∈
      Subgroup.normalClosure (relSet (kf a b 6)) :=
    Subgroup.subset_normalClosure (Or.inr (Or.inr ⟨0, rfl⟩))
  have e3 : (3 : ZMod 9).val = 3 := rfl
  have e6 : (kf a b 6 3).val = 6 := rfl
  have e0 : (((0 : Fin 3).val : ZMod 9) - kf a b 6 ((0 : Fin 3).val : ZMod 9)).val = 0 := rfl
  rw [e3, e6] at mH
  rw [e0, pow_zero, one_mul] at mT
  rw [← QuotientGroup.eq_one_iff] at m9 mH mT ⊢
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv] at m9 mH mT ⊢
  generalize ((FreeGroup.of false : FreeGroup Bool) :
    FreeGroup Bool ⧸ Subgroup.normalClosure (relSet (kf a b 6))) = U at m9 mH mT ⊢
  generalize ((FreeGroup.of true : FreeGroup Bool) :
    FreeGroup Bool ⧸ Subgroup.normalClosure (relSet (kf a b 6))) = Y at m9 mH mT ⊢
  have c1 : Y * U ^ 3 * Y⁻¹ = U ^ 6 := mul_inv_eq_one.mp mH
  have c2 : Y * U ^ 6 * Y⁻¹ = U ^ 3 := by
    calc Y * U ^ 6 * Y⁻¹ = (Y * U ^ 3 * Y⁻¹) * (Y * U ^ 3 * Y⁻¹) := by group
      _ = U ^ 9 * U ^ 3 := by rw [c1]; group
      _ = U ^ 3 := by rw [m9, one_mul]
  have c3 : U ^ 3 = U ^ 3 * U ^ 3 := by
    calc U ^ 3 = (Y * Y * Y) * U ^ 3 * (Y * Y * Y)⁻¹ := by rw [← pow_three', mT]; group
      _ = Y * (Y * (Y * U ^ 3 * Y⁻¹) * Y⁻¹) * Y⁻¹ := by group
      _ = U ^ 3 * U ^ 3 := by rw [c1, c2, c1]; group
  exact (left_eq_mul.mp c3)

def UAf : Fin 27 → Fin 27 :=
  ![1, 3, 0, 9, 8, 7, 2, 17, 18, 19, 20, 22, 4, 5, 6, 24, 25, 21, 23, 26, 16, 10, 15, 11, 12,
    13, 14]
def UAi : Fin 27 → Fin 27 :=
  ![2, 0, 6, 1, 12, 13, 14, 5, 4, 3, 21, 23, 24, 25, 26, 22, 20, 7, 8, 9, 10, 17, 11, 18, 15,
    16, 19]
def YAf : Fin 27 → Fin 27 :=
  ![0, 4, 7, 10, 5, 1, 15, 8, 2, 9, 11, 3, 22, 17, 14, 16, 6, 20, 12, 23, 13, 19, 18, 21, 26,
    24, 25]
def YAi : Fin 27 → Fin 27 :=
  ![0, 5, 8, 11, 1, 4, 16, 2, 7, 9, 3, 10, 18, 20, 14, 6, 15, 13, 22, 21, 17, 23, 12, 19, 25,
    26, 24]
def UBf : Fin 9 → Fin 9 := ![1, 2, 0, 6, 5, 8, 7, 3, 4]
def UBi : Fin 9 → Fin 9 := ![2, 0, 1, 7, 8, 4, 3, 6, 5]
def YBf : Fin 9 → Fin 9 := ![0, 3, 5, 4, 1, 6, 2, 7, 8]
def YBi : Fin 9 → Fin 9 := ![0, 4, 6, 1, 3, 2, 5, 7, 8]

theorem invA : (∀ x, UAi (UAf x) = x) ∧ (∀ x, UAf (UAi x) = x) ∧
    (∀ x, YAi (YAf x) = x) ∧ (∀ x, YAf (YAi x) = x) := by decide

theorem invB : (∀ x, UBi (UBf x) = x) ∧ (∀ x, UBf (UBi x) = x) ∧
    (∀ x, YBi (YBf x) = x) ∧ (∀ x, YBf (YBi x) = x) := by decide

def UA : Equiv.Perm (Fin 27) := ⟨UAf, UAi, invA.1, invA.2.1⟩
def YA : Equiv.Perm (Fin 27) := ⟨YAf, YAi, invA.2.2.1, invA.2.2.2⟩
def UB : Equiv.Perm (Fin 9) := ⟨UBf, UBi, invB.1, invB.2.1⟩
def YB : Equiv.Perm (Fin 9) := ⟨YBf, YBi, invB.2.2.1, invB.2.2.2⟩

theorem chkA : UA ^ 9 = 1 ∧ (∀ g : ZMod 9, UA ^ g.val = 1 → g = 0) ∧
    ∀ a b : ZMod 9, a.val % 3 = 2 → b.val % 3 = 1 →
      (∀ h' : ZMod 9, YA * UA ^ (3 * h').val * YA⁻¹ * (UA ^ (kf a b 3 (3 * h')).val)⁻¹ = 1) ∧
      (∀ t : Fin 3, (UA ^ ((t.val : ZMod 9) - kf a b 3 (t.val : ZMod 9)).val * YA) ^ 3 = 1) := by
  decide +kernel

theorem chkB : UB ^ 9 = 1 ∧ (∀ g : ZMod 9, UB ^ g.val = 1 → ∃ h : ZMod 9, g = 3 * h) ∧
    ∀ a b : ZMod 9, a.val % 3 = 2 → b.val % 3 = 1 →
      (∀ h' : ZMod 9, YB * UB ^ (3 * h').val * YB⁻¹ * (UB ^ (kf a b 6 (3 * h')).val)⁻¹ = 1) ∧
      (∀ t : Fin 3, (UB ^ ((t.val : ZMod 9) - kf a b 6 (t.val : ZMod 9)).val * YB) ^ 3 = 1) := by
  decide +kernel

theorem classify : ∀ a b c : ZMod 9,
    (kf a b c (3 + 6) = kf a b c 3 + kf a b c 6 ∧
    kf a b c 3 ≠ kf a b c 0 ∧ kf a b c 1 ≠ kf a b c 0 ∧ kf a b c 1 ≠ kf a b c 3 ∧
    kf a b c 1 ≠ kf a b c 6 ∧ kf a b c 2 ≠ kf a b c 0 ∧ kf a b c 2 ≠ kf a b c 3 ∧
    kf a b c 2 ≠ kf a b c 6 ∧ kf a b c 1 ≠ kf a b c 2 ∧ kf a b c 1 ≠ kf a b c 5 ∧
    kf a b c 1 ≠ kf a b c 8 ∧ (∃ g : ZMod 9, ¬ ∃ h : ZMod 9, kf a b c g - g = 3 * h)) →
    (c = 3 ∨ c = 6) ∧ a.val % 3 = 2 ∧ b.val % 3 = 1 := by
  decide +kernel

theorem main (κ : ZMod 9 ≃ ZMod 9)
    (h1 : ∀ h g : ZMod 9, (∃ h' : ZMod 9, h = 3 * h') → κ (h + g) = κ h + κ g)
    (h2 : ∃ g : ZMod 9, ¬ ∃ h : ZMod 9, κ g - g = 3 * h) (g : ZMod 9) :
    FreeGroup.of false ^ g.val ∈ Subgroup.normalClosure (relSet κ) ↔
      g = 0 ∨ (κ 3 = 6 ∧ ∃ h : ZMod 9, g = 3 * h) := by
  have hfun : (κ : ZMod 9 → ZMod 9) = kf (κ 1) (κ 2) (κ 3) := funext (kform κ h1)
  have h36 := h1 3 6 ⟨1, by decide⟩
  have hinj := κ.injective
  generalize κ 1 = a at hfun
  generalize κ 2 = b at hfun
  generalize κ 3 = c at hfun
  rw [hfun] at h2 h36 hinj
  rw [hfun]
  obtain ⟨hc, ha, hb⟩ := classify a b c ⟨h36,
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hinj.ne (by decide), hinj.ne (by decide), h2⟩
  rcases hc with rfl | rfl
  · constructor
    · intro hg
      left
      exact chkA.2.1 g (kill UA YA (kf a b 3) chkA.1 (chkA.2.2 a b ha hb).1
        (chkA.2.2 a b ha hb).2 g hg)
    · rintro (rfl | ⟨h, -⟩)
      · simp
      · exact absurd h (by decide)
  · constructor
    · intro hg
      right
      exact ⟨rfl, chkB.2.1 g (kill UB YB (kf a b 6) chkB.1 (chkB.2.2 a b ha hb).1
        (chkB.2.2 a b ha hb).2 g hg)⟩
    · rintro (rfl | ⟨-, h, rfl⟩)
      · simp
      · have hd : ∀ h : ZMod 9, 3 ∣ (3 * h).val := by decide
        obtain ⟨m, hm⟩ := hd h
        rw [hm, pow_mul]
        exact Subgroup.pow_mem _ (u3mem a b) m

theorem wishpool_solution : wishpool_target_prop := by
  intro κ θ h1 h2 h3 relators g
  exact main κ h1 h2 g
