import Target


/-- Permutations whose strict excedances at positions from `c` on are prescribed by `b`. -/
noncomputable def Kurkov.K (b : ℕ → Bool) (c M : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin M) //
    ∀ j : Fin M, c ≤ j.val → (j < σ j ↔ b (j.val - c) = true)}

def Kurkov.cons (e : Bool) (b : ℕ → Bool) : ℕ → Bool
  | 0 => e
  | n + 1 => b n

theorem Kurkov.K_base (b : ℕ → Bool) (c : ℕ) : Kurkov.K b c c = c.factorial := by
  unfold Kurkov.K
  have : ∀ σ : Equiv.Perm (Fin c),
      ∀ j : Fin c, c ≤ j.val → (j < σ j ↔ b (j.val - c) = true) :=
    fun σ j h => absurd j.isLt (by omega)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv this), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

theorem Kurkov.K_split (b : ℕ → Bool) (c M : ℕ) (h : c < M) :
    Kurkov.K (Kurkov.cons true b) c M + Kurkov.K (Kurkov.cons false b) c M
      = Kurkov.K b (c + 1) M := by
  classical
  unfold Kurkov.K
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (H | H) <;> intro j hj <;> have := H j (by omega) <;>
        rw [show j.val - c = (j.val - (c + 1)) + 1 by omega] at this <;> exact this
    · intro H
      by_cases hc : (⟨c, h⟩ : Fin M) < σ ⟨c, h⟩
      · left
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with e | e
        · obtain rfl : j = ⟨c, h⟩ := Fin.ext e.symm
          simpa [Kurkov.cons] using hc
        · rw [show j.val - c = (j.val - (c + 1)) + 1 by omega]
          exact H j e
      · right
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with e | e
        · obtain rfl : j = ⟨c, h⟩ := Fin.ext e.symm
          simpa [Kurkov.cons] using hc
        · rw [show j.val - c = (j.val - (c + 1)) + 1 by omega]
          exact H j e
  · rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have a := h1 ⟨c, h⟩ le_rfl
    have b := h2 ⟨c, h⟩ le_rfl
    simp [Kurkov.cons] at a b
    exact absurd a (not_lt.mpr b)

/-- Insert position `p` with value `v`. -/
def Kurkov.ins {M : ℕ} (p v : Fin (M + 1)) (τ : Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin (M + 1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' v).symm)

theorem Kurkov.ins_self {M : ℕ} (p v : Fin (M + 1)) (τ : Equiv.Perm (Fin M)) :
    Kurkov.ins p v τ p = v := by
  simp [Kurkov.ins]

theorem Kurkov.ins_above {M : ℕ} (p v : Fin (M + 1)) (τ : Equiv.Perm (Fin M)) (j : Fin M) :
    Kurkov.ins p v τ (p.succAbove j) = v.succAbove (τ j) := by
  simp [Kurkov.ins]

theorem Kurkov.ins_surj {M : ℕ} (p : Fin (M + 1)) (σ : Equiv.Perm (Fin (M + 1))) :
    ∃ τ, Kurkov.ins p (σ p) τ = σ := by
  have h : ∀ j : Fin M, ∃ k : Fin M, (σ p).succAbove k = σ (p.succAbove j) := fun j =>
    Fin.exists_succAbove_eq (fun e => Fin.succAbove_ne p j (σ.injective e))
  choose f hf using h
  have inj : Function.Injective f := by
    intro a b e
    have := (hf a).symm.trans ((congrArg _ e).trans (hf b))
    exact Fin.succAbove_right_injective (σ.injective this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  ext x
  rcases Fin.eq_self_or_eq_succAbove p x with rfl | ⟨j, rfl⟩
  · rw [Kurkov.ins_self]
  · rw [Kurkov.ins_above]
    simp [hf]

theorem Kurkov.ins_inj {M : ℕ} (p v : Fin (M + 1)) : Function.Injective (Kurkov.ins p v) := by
  intro a b e
  ext j
  have := congrArg (fun s : Equiv.Perm (Fin (M + 1)) => s (p.succAbove j)) e
  simp only [Kurkov.ins_above] at this
  rw [Fin.succAbove_right_injective this]

theorem Kurkov.ins_lt {M : ℕ} (p v : Fin (M + 1)) (τ : Equiv.Perm (Fin M)) (j : Fin M)
    (hv : v ≤ p) (hj : p.val ≤ j.val) :
    p.succAbove j < Kurkov.ins p v τ (p.succAbove j) ↔ j < τ j := by
  rw [Kurkov.ins_above, Fin.succAbove_of_le_castSucc p j (by
    rw [Fin.le_def]; simpa using hj)]
  have hv' : v.val ≤ p.val := hv
  rcases lt_or_ge (τ j).castSucc v with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    simp only [Fin.lt_def, Fin.val_succ]
    omega

theorem Kurkov.K_false (b : ℕ → Bool) (c M : ℕ) (h : c ≤ M) :
    Kurkov.K (Kurkov.cons false b) c (M + 1) = (c + 1) * Kurkov.K b c M := by
  classical
  unfold Kurkov.K
  let p : Fin (M + 1) := ⟨c, by omega⟩
  have hab : ∀ j : Fin M, c ≤ (p.succAbove j).val → c ≤ j.val := by
    intro j hj
    by_contra hlt
    rw [Fin.succAbove_of_castSucc_lt p j (by rw [Fin.lt_def]; simp [p]; omega)] at hj
    simp at hj
    omega
  have hval : ∀ j : Fin M, c ≤ j.val → (p.succAbove j).val = j.val + 1 := by
    intro j hj
    rw [Fin.succAbove_of_le_castSucc p j (by rw [Fin.le_def]; simpa [p] using hj)]
    simp
  let F : Fin (c + 1) × {τ : Equiv.Perm (Fin M) //
      ∀ j : Fin M, c ≤ j.val → (j < τ j ↔ b (j.val - c) = true)} →
      {σ : Equiv.Perm (Fin (M + 1)) //
      ∀ j : Fin (M + 1), c ≤ j.val → (j < σ j ↔ Kurkov.cons false b (j.val - c) = true)} :=
    fun x => ⟨Kurkov.ins p ⟨x.1.val, by omega⟩ x.2.1, by
      intro j hj
      rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨k, rfl⟩
      · rw [Kurkov.ins_self]
        simp only [p, Nat.sub_self, Kurkov.cons, Fin.lt_def]
        have := x.1.isLt
        simp
        omega
      · have hk := hab k hj
        rw [Kurkov.ins_lt p _ _ k (by rw [Fin.le_def]; simp [p]; omega) hk, hval k hk,
          x.2.2 k hk, show k.val + 1 - c = (k.val - c) + 1 by omega]
        rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨v, τ, hτ⟩ ⟨w, ρ, hρ⟩ e
      have e' := congrArg Subtype.val e
      simp only [F] at e'
      have h1 := congrArg (fun s : Equiv.Perm (Fin (M + 1)) => s p) e'
      simp only [Kurkov.ins_self] at h1
      obtain rfl : v = w := Fin.ext (by simpa using h1)
      have h2 := Kurkov.ins_inj _ _ e'
      subst h2
      rfl
    · rintro ⟨σ, hσ⟩
      have hp : (σ p).val ≤ c := by
        have := hσ p le_rfl
        simp only [p, Nat.sub_self, Kurkov.cons, Fin.lt_def] at this
        simpa using this
      obtain ⟨τ, hτ⟩ := Kurkov.ins_surj p σ
      refine ⟨⟨⟨(σ p).val, by omega⟩, τ, ?_⟩, Subtype.ext hτ⟩
      intro j hj
      rw [← Kurkov.ins_lt p (σ p) τ j hp hj, hτ, hσ _ (by rw [hval j hj]; omega), hval j hj,
        show j.val + 1 - c = (j.val - c) + 1 by omega]
      rfl
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fin]


noncomputable def Kurkov.U : ℕ → (ℕ → Bool) → ℕ → ℚ
  | 0, _, _ => 1
  | L + 1, b, x =>
    if b 0 = true then
      (x : ℚ) * (Kurkov.U L (fun j => b (j + 1)) (x + 1) - Kurkov.U L (fun j => b (j + 1)) x)
    else (x : ℚ) * Kurkov.U L (fun j => b (j + 1)) x

theorem Kurkov.cons_eta (b : ℕ → Bool) : Kurkov.cons (b 0) (fun j => b (j + 1)) = b := by
  funext j; cases j <;> rfl

theorem Kurkov.K_eq (L : ℕ) : ∀ (b : ℕ → Bool) (c : ℕ),
    (Kurkov.K b c (c + L) : ℚ) = (c.factorial : ℚ) * Kurkov.U L b (c + 1) := by
  induction L with
  | zero => intro b c; simp [Kurkov.K_base, Kurkov.U]
  | succ L ih =>
    intro b c
    have hf := Kurkov.K_false (fun j => b (j + 1)) c (c + L) (by omega)
    have hs := Kurkov.K_split (fun j => b (j + 1)) c (c + L + 1) (by omega)
    have h1 := ih (fun j => b (j + 1)) c
    have h2 := ih (fun j => b (j + 1)) (c + 1)
    rw [show c + 1 + L = c + L + 1 by omega] at h2
    have hf' : (Kurkov.K (Kurkov.cons false fun j => b (j + 1)) c (c + L + 1) : ℚ)
        = ((c : ℚ) + 1) * Kurkov.K (fun j => b (j + 1)) c (c + L) := by exact_mod_cast hf
    have hs' : (Kurkov.K (Kurkov.cons true fun j => b (j + 1)) c (c + L + 1) : ℚ)
        + Kurkov.K (Kurkov.cons false fun j => b (j + 1)) c (c + L + 1)
        = Kurkov.K (fun j => b (j + 1)) (c + 1) (c + L + 1) := by exact_mod_cast hs
    rw [← add_assoc]
    by_cases hb : b 0 = true
    · rw [← Kurkov.cons_eta b, hb]
      simp only [Kurkov.U, Kurkov.cons, ite_true]
      rw [hf', h1, h2] at hs'
      rw [eq_sub_of_add_eq hs', Nat.factorial_succ]
      push_cast
      ring
    · have hb' : b 0 = false := by simpa using hb
      rw [← Kurkov.cons_eta b, hb']
      simp only [Kurkov.U, Kurkov.cons]
      rw [hf', h1]
      push_cast
      ring

/-- Signed weights. -/
noncomputable def Kurkov.Phi (z : ℤ → ℚ) (n : ℕ) (u : ℕ → ℚ) : ℚ :=
  ∑ k ∈ Finset.range n, (-1 : ℚ) ^ (n + 1 + k) * (k.factorial : ℚ) * z ((k : ℤ) + 1) * u (k + 1)

def Kurkov.T (z : ℤ → ℚ) : ℤ → ℚ := fun i => z (i - 1) + (i : ℚ) * z i

def Kurkov.Supp (z : ℤ → ℚ) (n : ℕ) : Prop := (∀ i : ℤ, i ≤ 0 → z i = 0) ∧ ∀ i : ℤ, (n : ℤ) < i → z i = 0

theorem Kurkov.Supp_T {z : ℤ → ℚ} {n : ℕ} (h : Kurkov.Supp z n) :
    Kurkov.Supp (Kurkov.T z) (n + 1) := by
  constructor
  · intro i hi
    simp [Kurkov.T, h.1 i hi, h.1 (i - 1) (by omega)]
  · intro i hi
    push_cast at hi
    simp [Kurkov.T, h.2 i (by omega), h.2 (i - 1) (by omega)]

theorem Kurkov.Phi_E (z : ℤ → ℚ) (n : ℕ) (u : ℕ → ℚ) (h : Kurkov.Supp z n) :
    Kurkov.Phi z n (fun x => (x : ℚ) * (u (x + 1) - u x)) = Kurkov.Phi (Kurkov.T z) (n + 1) u := by
  have e : Kurkov.Phi (Kurkov.T z) (n + 1) u
      = ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (n + k) * (k.factorial : ℚ) * z (k : ℤ) * u (k + 1)
        + ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (n + k) * (k.factorial : ℚ) * (((k : ℚ) + 1) * z ((k : ℤ) + 1)) * u (k + 1) := by
    unfold Kurkov.Phi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Kurkov.T, add_sub_cancel_right]
    rw [show n + 1 + 1 + k = n + k + 2 by omega, pow_add]
    push_cast
    ring
  rw [e, Finset.sum_range_succ', Finset.sum_range_succ (n := n)]
  have z0 : z ((0 : ℕ) : ℤ) = 0 := h.1 _ (by simp)
  have zn : z ((n : ℤ) + 1) = 0 := h.2 _ (by omega)
  rw [z0, zn]
  simp only [mul_zero, zero_mul, add_zero]
  rw [← Finset.sum_add_distrib]
  unfold Kurkov.Phi
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.factorial_succ, show n + 1 + k = n + k + 1 by omega,
    show n + (k + 1) = n + k + 1 by omega, pow_succ]
  push_cast
  ring

theorem Kurkov.Phi_N (z : ℤ → ℚ) (n : ℕ) (u : ℕ → ℚ) :
    Kurkov.Phi z n (fun x => (x : ℚ) * u x) = Kurkov.Phi (fun i => (i : ℚ) * z i) n u := by
  unfold Kurkov.Phi
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

theorem Kurkov.run_E (a : ℕ) : ∀ (b : ℕ → Bool) (z : ℤ → ℚ) (n L : ℕ), Kurkov.Supp z n →
    (∀ i < a, b i = true) →
    Kurkov.Phi z n (Kurkov.U (a + L) b)
      = Kurkov.Phi (Kurkov.T^[a] z) (n + a) (Kurkov.U L (fun j => b (j + a)))
    ∧ Kurkov.Supp (Kurkov.T^[a] z) (n + a) := by
  induction a with
  | zero => intro b z n L h _; simpa using h
  | succ a ih =>
    intro b z n L h hb
    have hu : Kurkov.U (a + 1 + L) b = fun x : ℕ => (x : ℚ) *
        (Kurkov.U (a + L) (fun j => b (j + 1)) (x + 1) - Kurkov.U (a + L) (fun j => b (j + 1)) x) := by
      funext x
      rw [show a + 1 + L = (a + L) + 1 by omega]
      simp [Kurkov.U, hb 0 (by omega)]
    rw [hu, Kurkov.Phi_E z n _ h]
    have := ih (fun j => b (j + 1)) (Kurkov.T z) (n + 1) L (Kurkov.Supp_T h)
      (fun i hi => hb (i + 1) (by omega))
    rw [Function.iterate_succ_apply, show n + (a + 1) = n + 1 + a by omega]
    refine ⟨this.1.trans ?_, this.2⟩
    simp only [show ∀ j, j + a + 1 = j + (a + 1) from fun j => by omega]

theorem Kurkov.U_pow (L : ℕ) : ∀ (b : ℕ → Bool), (∀ i < L, b i = false) →
    ∀ x : ℕ, Kurkov.U L b x = (x : ℚ) ^ L := by
  induction L with
  | zero => intro b _ x; simp [Kurkov.U]
  | succ L ih =>
    intro b hb x
    simp only [Kurkov.U, hb 0 (by omega)]
    have h := ih (fun j => b (j + 1)) (fun i hi => hb (i + 1) (by omega)) x
    simp [h, pow_succ']

/-- Scaled finite difference. -/
noncomputable def Kurkov.R (p : ℕ) (i : ℚ) (j : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (j + 1), (i - (k : ℚ)) ^ p * (j.choose k : ℚ) * (-1 : ℚ) ^ k) / (j.factorial : ℚ)

theorem Kurkov.R_zero (i : ℚ) (j : ℕ) : Kurkov.R 0 i j = if j = 0 then 1 else 0 := by
  unfold Kurkov.R
  have h := Int.alternating_sum_range_choose (n := j)
  have h' : (∑ k ∈ Finset.range (j + 1), (-1 : ℚ) ^ k * (j.choose k : ℚ)) = if j = 0 then 1 else 0 := by
    have := congrArg (fun t : ℤ => (t : ℚ)) h
    push_cast at this
    exact this
  have e : (∑ k ∈ Finset.range (j + 1), (i - (k : ℚ)) ^ 0 * (j.choose k : ℚ) * (-1 : ℚ) ^ k)
      = if j = 0 then 1 else 0 := by
    rw [← h']
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e]
  split_ifs with hj
  · simp [hj]
  · simp

theorem Kurkov.R_succ_zero (p : ℕ) (i : ℚ) : Kurkov.R (p + 1) i 0 = i * Kurkov.R p i 0 := by
  simp [Kurkov.R, pow_succ']

theorem Kurkov.R_succ (p : ℕ) (i : ℚ) (j : ℕ) :
    Kurkov.R (p + 1) i (j + 1) = i * Kurkov.R p i (j + 1) + Kurkov.R p (i - 1) j := by
  unfold Kurkov.R
  have key : (∑ k ∈ Finset.range (j + 1 + 1), (i - (k : ℚ)) ^ (p + 1) * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k)
      = i * (∑ k ∈ Finset.range (j + 1 + 1), (i - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k)
        + ((j : ℚ) + 1) * (∑ k ∈ Finset.range (j + 1), (i - 1 - (k : ℚ)) ^ p * (j.choose k : ℚ) * (-1 : ℚ) ^ k) := by
    have s : (∑ k ∈ Finset.range (j + 1 + 1), (i - (k : ℚ)) ^ (p + 1) * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k)
      = i * (∑ k ∈ Finset.range (j + 1 + 1), (i - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k)
        - ∑ k ∈ Finset.range (j + 1 + 1), (k : ℚ) * ((i - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [s, Finset.sum_range_succ' (fun k : ℕ => (k : ℚ) * ((i - (k : ℚ)) ^ p * ((j + 1).choose k : ℚ) * (-1 : ℚ) ^ k)),
      sub_eq_add_neg, Finset.mul_sum (a := (j : ℚ) + 1)]
    congr 1
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have c : ((j : ℚ) + 1) * (j.choose k : ℚ) = ((j + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq j k
    push_cast
    rw [show i - ((k : ℚ) + 1) = i - 1 - k by ring, pow_succ]
    linear_combination (-(i - 1 - (k : ℚ)) ^ p * (-1 : ℚ) ^ k) * c
  rw [key, Nat.factorial_succ]
  have h1 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((j : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem Kurkov.R_high (p : ℕ) : ∀ (i : ℚ) (j : ℕ), p < j → Kurkov.R p i j = 0 := by
  induction p with
  | zero => intro i j h; rw [Kurkov.R_zero, ite_eq_right (by omega)]
  | succ p ih =>
    intro i j h
    obtain ⟨j, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    rw [Kurkov.R_succ, ih _ _ (by omega), ih _ _ (by omega)]
    ring

theorem Kurkov.R_top (p : ℕ) : ∀ i : ℚ, Kurkov.R p i p = 1 := by
  induction p with
  | zero => intro i; rw [Kurkov.R_zero, ite_eq_left rfl]
  | succ p ih => intro i; rw [Kurkov.R_succ, Kurkov.R_high p _ _ (by omega), ih]; ring

theorem Kurkov.iter_T (Y : ℤ → ℚ) (p : ℕ) : ∀ i : ℤ,
    (Kurkov.T^[p] Y) i = ∑ j ∈ Finset.range (p + 1), Y (i - (j : ℤ)) * Kurkov.R p (i : ℚ) j := by
  induction p with
  | zero => intro i; simp [Kurkov.R_zero]
  | succ p ih =>
    intro i
    rw [Function.iterate_succ_apply']
    simp only [Kurkov.T]
    rw [ih, ih]
    have h1 : ∑ j ∈ Finset.range (p + 1), Y (i - ((j + 1 : ℕ) : ℤ)) * Kurkov.R p (i : ℚ) (j + 1)
        + Y (i - ((0 : ℕ) : ℤ)) * Kurkov.R p (i : ℚ) 0
        = ∑ j ∈ Finset.range (p + 1), Y (i - (j : ℤ)) * Kurkov.R p (i : ℚ) j := by
      rw [← Finset.sum_range_succ' (fun j : ℕ => Y (i - (j : ℤ)) * Kurkov.R p (i : ℚ) j),
        Finset.sum_range_succ, Kurkov.R_high p _ (p + 1) (by omega)]
      ring
    conv_rhs => rw [Finset.sum_range_succ']
    have e : ∀ j : ℕ, Y (i - ((j + 1 : ℕ) : ℤ)) * Kurkov.R (p + 1) (i : ℚ) (j + 1)
        = (i : ℚ) * (Y (i - ((j + 1 : ℕ) : ℤ)) * Kurkov.R p (i : ℚ) (j + 1))
          + Y (i - 1 - (j : ℤ)) * Kurkov.R p ((i - 1 : ℤ) : ℚ) j := by
      intro j
      rw [Kurkov.R_succ, show i - ((j + 1 : ℕ) : ℤ) = i - 1 - (j : ℤ) by push_cast; ring]
      push_cast
      ring
    simp only [e]
    rw [Finset.sum_add_distrib, Kurkov.R_succ_zero, ← Finset.mul_sum, ← h1]
    ring


theorem Kurkov.T_st (n : ℕ) :
    Kurkov.T (kurkovA329369ConjectureFiveStirling n) = kurkovA329369ConjectureFiveStirling (n + 1) := by
  funext i
  rcases lt_trichotomy i 0 with h | h | h
  · simp [Kurkov.T, kurkovA329369ConjectureFiveStirling, h, show i - 1 < 0 by omega]
  · subst h
    simp [Kurkov.T, kurkovA329369ConjectureFiveStirling, kurkovA329369ConjectureFiveStirlingNat]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = (t : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
    have e1 : ((t : ℤ) + 1 - 1).toNat = t := by omega
    have e2 : ((t : ℤ) + 1).toNat = t + 1 := by omega
    simp only [Kurkov.T, kurkovA329369ConjectureFiveStirling, e1, e2,
      show ¬ ((t : ℤ) + 1 - 1 < 0) by omega, show ¬ ((t : ℤ) + 1 < 0) by omega, ite_false,
      kurkovA329369ConjectureFiveStirlingNat]
    push_cast
    ring

theorem Kurkov.iter_st (a n : ℕ) :
    Kurkov.T^[a] (kurkovA329369ConjectureFiveStirling n)
      = kurkovA329369ConjectureFiveStirling (n + a) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ih, Kurkov.T_st]; rfl

theorem Kurkov.Supp_one : Kurkov.Supp (kurkovA329369ConjectureFiveStirling 1) 1 := by
  constructor
  · intro i hi
    rcases lt_or_eq_of_le hi with h | h
    · simp [kurkovA329369ConjectureFiveStirling, h]
    · subst h
      simp [kurkovA329369ConjectureFiveStirling, kurkovA329369ConjectureFiveStirlingNat]
  · intro i hi
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = (t : ℤ) + 2 := ⟨(i - 2).toNat, by push_cast at hi; omega⟩
    have e2 : ((t : ℤ) + 2).toNat = t + 2 := by omega
    simp [kurkovA329369ConjectureFiveStirling, e2, kurkovA329369ConjectureFiveStirlingNat]

theorem Kurkov.Phi_one (u : ℕ → ℚ) :
    Kurkov.Phi (kurkovA329369ConjectureFiveStirling 1) 1 u = u 1 := by
  simp [Kurkov.Phi, kurkovA329369ConjectureFiveStirling, kurkovA329369ConjectureFiveStirlingNat]

/-- The printed coefficient is an iterated Stirling recursion. -/
theorem Kurkov.coeff (N p : ℕ) (hp : 0 < p) (i : ℤ) :
    (Kurkov.T^[p] (fun k : ℤ => (k : ℚ) * kurkovA329369ConjectureFiveStirling N k)) i
      = ((i : ℚ) - (p : ℚ) + 1) * kurkovA329369ConjectureFiveStirling (N + p) i
        - kurkovA329369ConjectureFiveStirling N (i - (p : ℤ))
        + ∑ j ∈ Finset.range (p - 1), ((p : ℚ) - (j : ℚ) - 1)
            * kurkovA329369ConjectureFiveStirling N (i - (j : ℤ)) * Kurkov.R p (i : ℚ) j := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [← Kurkov.iter_st (q + 1) N, Kurkov.iter_T, Kurkov.iter_T]
  have h : ∑ j ∈ Finset.range (q + 1 + 1), ((q : ℚ) - (j : ℚ))
            * kurkovA329369ConjectureFiveStirling N (i - (j : ℤ)) * Kurkov.R (q + 1) (i : ℚ) j
      = (∑ j ∈ Finset.range q, (((q + 1 : ℕ) : ℚ) - (j : ℚ) - 1)
            * kurkovA329369ConjectureFiveStirling N (i - (j : ℤ)) * Kurkov.R (q + 1) (i : ℚ) j)
        - kurkovA329369ConjectureFiveStirling N (i - ((q + 1 : ℕ) : ℤ)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Kurkov.R_top]
    have : ∀ j : ℕ, (((q + 1 : ℕ) : ℚ) - (j : ℚ) - 1) = (q : ℚ) - j := by intro j; push_cast; ring
    simp only [this]
    push_cast
    ring
  rw [show q + 1 - 1 = q by omega]
  have h' := eq_add_of_sub_eq h.symm
  rw [h', Finset.mul_sum]
  have : ∀ a b c d : ℚ, a = b + c → a = b - d + (c + d) := by intros; linarith
  apply this
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

theorem Kurkov.eval (a p m : ℕ) (b : ℕ → Bool) (h1 : ∀ i < a, b i = true) (h2 : b a = false)
    (h3 : ∀ i < p, b (i + (a + 1)) = true) (h4 : ∀ i < m + 1, b (i + (a + 1 + p)) = false) :
    Kurkov.U (a + (p + (m + 1) + 1)) b 1
      = Kurkov.Phi (Kurkov.T^[p] (fun k : ℤ => (k : ℚ) * kurkovA329369ConjectureFiveStirling (a + 1) k))
          (a + 1 + p) (fun x => (x : ℚ) ^ (m + 1)) := by
  rw [← Kurkov.Phi_one (Kurkov.U (a + (p + (m + 1) + 1)) b)]
  obtain ⟨e1, s1⟩ := Kurkov.run_E a b _ 1 (p + (m + 1) + 1) Kurkov.Supp_one h1
  rw [e1]
  rw [Kurkov.iter_st] at s1 ⊢
  have hu : Kurkov.U (p + (m + 1) + 1) (fun j => b (j + a))
      = fun x : ℕ => (x : ℚ) * Kurkov.U (p + (m + 1)) (fun j => b (j + (a + 1))) x := by
    funext x
    simp only [Kurkov.U, Nat.zero_add, h2, show ∀ j, j + 1 + a = j + (a + 1) from fun j => by omega]
    simp
  rw [hu, Kurkov.Phi_N, show 1 + a = a + 1 by omega] at *
  have s2 : Kurkov.Supp (fun k : ℤ => (k : ℚ) * kurkovA329369ConjectureFiveStirling (a + 1) k) (a + 1) :=
    ⟨fun i hi => by simp [s1.1 i hi], fun i hi => by simp [s1.2 i hi]⟩
  obtain ⟨e2, _⟩ := Kurkov.run_E p (fun j => b (j + (a + 1))) _ (a + 1) (m + 1) s2 h3
  rw [e2]
  congr 1
  funext x
  exact Kurkov.U_pow _ _ (fun i hi => by
    show b (i + p + (a + 1)) = false
    rw [show i + p + (a + 1) = i + (a + 1 + p) by omega]
    exact h4 i hi) x

theorem Kurkov.term (a p m : ℕ) (ha : 0 < a) :
    (kurkovA329369ConjectureFiveTerm (2 ^ m * (2 ^ (a + 1 + p) - 2 ^ p - 1)) : ℚ)
      = Kurkov.Phi (Kurkov.T^[p] (fun k : ℤ => (k : ℚ) * kurkovA329369ConjectureFiveStirling (a + 1) k))
          (a + 1 + p) (fun x => (x : ℚ) ^ (m + 1)) := by
  set q := 2 ^ m * (2 ^ (a + 1 + p) - 2 ^ p - 1) with hq
  have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hpa : 2 ^ (a + p) = 2 ^ p * 2 ^ a := by rw [pow_add]; ring
  have ha2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have hlow : 2 ^ p + 1 ≤ 2 ^ (a + p) := by rw [hpa]; nlinarith
  have hpow : 2 ^ (a + 1 + p) = 2 * 2 ^ (a + p) := by rw [show a + 1 + p = (a + p) + 1 by omega, pow_succ]; ring
  have hlt : 2 ^ p < 2 ^ (a + 1 + p) := by omega
  have hr1 : 2 ^ (a + p) ≤ 2 ^ (a + 1 + p) - 2 ^ p - 1 := by omega
  have hr2 : 2 ^ (a + 1 + p) - 2 ^ p - 1 < 2 ^ (a + 1 + p) := by omega
  have q1 : 2 ^ (m + (a + p)) ≤ q := by rw [pow_add]; exact Nat.mul_le_mul_left _ hr1
  have q2 : q < 2 ^ (m + (a + p) + 1) := by
    rw [show m + (a + p) + 1 = m + (a + 1 + p) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hr2 (by positivity)
  have q0 : q ≠ 0 := by
    have : 0 < 2 ^ (m + (a + p)) := by positivity
    omega
  have hlog : q.log2 = m + (a + p) := (Nat.log2_eq_iff q0).2 ⟨q1, q2⟩
  have hbit : ∀ t, q.testBit t = (decide (t ≥ m) && (decide (t - m < a + 1 + p) && !decide (p = t - m))) := by
    intro t
    rw [hq, Nat.testBit_two_pow_mul, Nat.sub_sub, Nat.testBit_two_pow_sub_succ hlt, Nat.testBit_two_pow]
  let b : ℕ → Bool := fun j => decide (j < m + (a + p) + 1) && q.testBit (m + (a + p) + 1 - 1 - j)
  have hT : kurkovA329369ConjectureFiveTerm q = Kurkov.K b 0 (0 + (a + (p + (m + 1) + 1))) := by
    unfold kurkovA329369ConjectureFiveTerm Kurkov.K
    rw [ite_eq_right q0, hlog, show 0 + (a + (p + (m + 1) + 1)) = m + (a + p) + 1 + 1 by omega]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro σ
    simp [b]
  rw [hT, Kurkov.K_eq]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.zero_add]
  apply Kurkov.eval
  · intro i hi
    simp only [b, hbit]
    simp
    omega
  · simp only [b, hbit]
    simp
    omega
  · intro i hi
    simp only [b, hbit]
    simp
    omega
  · intro i hi
    simp only [b, hbit]
    simp
    omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n m p _ hp hpn
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 + p := ⟨n - 1 - p, by omega⟩
  rw [Kurkov.term a p m (by omega)]
  unfold Kurkov.Phi
  rw [show a + 1 + p - p = a + 1 by omega]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  rw [show a + 1 + p + 1 - 1 = a + 1 + p by omega]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < a + 1 + p := Finset.mem_range.mp hk
  rw [Kurkov.coeff (a + 1) p hp]
  have hs : (-1 : ℚ) ^ (a + 1 + p + 1 + k) = (-1 : ℚ) ^ (a + 1 + p - (1 + k)) := by
    rw [show a + 1 + p + 1 + k = (a + 1 + p - (1 + k)) + 2 * (1 + k) by omega, pow_add, pow_mul]
    simp
  rw [hs, show 1 + k = k + 1 by omega, Nat.factorial_succ]
  have hsum : ∑ j ∈ Finset.range (p - 1), ((p : ℚ) - (j : ℚ) - 1)
            * kurkovA329369ConjectureFiveStirling (a + 1) ((k : ℤ) + 1 - (j : ℤ)) * Kurkov.R p (((k : ℤ) + 1 : ℤ) : ℚ) j
      = ∑ j ∈ Finset.range (p - 1), ((p : ℚ) - (j : ℚ) - 1)
            * kurkovA329369ConjectureFiveStirling (a + 1) (((k + 1 : ℕ) : ℤ) - (j : ℤ)) / (j.factorial : ℚ)
            * (∑ t ∈ Finset.range (j + 1), (((k + 1 : ℕ) : ℚ) - (t : ℚ)) ^ p * (j.choose t : ℚ) * (-1 : ℚ) ^ t) := by
    apply Finset.sum_congr rfl
    intro j _
    unfold Kurkov.R
    push_cast
    ring
  rw [hsum]
  push_cast
  ring
