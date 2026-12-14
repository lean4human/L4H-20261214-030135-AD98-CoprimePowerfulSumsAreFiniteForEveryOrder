import Target

private def powerful (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → p ^ 6 ∣ n

private theorem power_powerful (a : ℕ) : powerful (a ^ 6) := by
  intro p hp hd
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 6

private theorem mixed_powerful {c a b i j : ℕ} (hj : 0 < j) (hc : c ∣ b) :
    powerful (c * (a ^ 6) ^ i * (b ^ 6) ^ j) := by
  intro p hp hd
  have fromB (hb : p ∣ b) : p ^ 6 ∣ c * (a ^ 6) ^ i * (b ^ 6) ^ j :=
    dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hb 6).trans (dvd_pow_self _ (by omega))) _
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact fromB (h.trans hc)
    · have ha : p ∣ a := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h)
      have hi : i ≠ 0 := by
        intro he
        simp [he, hp.not_dvd_one] at h
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        ((pow_dvd_pow_of_dvd ha 6).trans (dvd_pow_self _ hi)) _) _
  · exact fromB (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))

private def witnesses (x y : ℕ) : Finset ℕ :=
  {(x - y)^6, 12*x^5*y, 40*x^3*y^3, 12*x*y^5}

private theorem descending {x y : ℕ} (hy : 0 < y) (hx : 768 * y < x) :
    12*x*y^5 < 40*x^3*y^3 ∧ 40*x^3*y^3 < 12*x^5*y ∧ 12*x^5*y < (x-y)^6 := by
  have hxy : y < x := by omega
  have hx0 : 0 < x := by omega
  have hpow : y^2 < x^2 := Nat.pow_lt_pow_left hxy (by decide)
  have hpow4 : 4*y^2 < x^2 := by
    have h := Nat.pow_lt_pow_left (by omega : 2*y < x) (by decide : 2 ≠ 0)
    simpa [mul_pow] using h
  constructor
  · have ht := Nat.mul_lt_mul_of_pos_left
      (show 12*y^2 < 40*x^2 by omega) (show 0 < x*y^3 by positivity)
    convert ht using 1 <;> ring
  constructor
  · have ht := Nat.mul_lt_mul_of_pos_left
      (show 40*y^2 < 12*x^2 by omega) (show 0 < x^3*y by positivity)
    convert ht using 1 <;> ring
  · have hpow6 := Nat.pow_le_pow_left (by omega : x ≤ 2*(x-y)) 6
    have ht := Nat.mul_lt_mul_of_pos_right hx (show 0 < x^5 by positivity)
    have he1 : 64*(12*x^5*y) = (768*y)*x^5 := by ring
    have he2 : (2*(x-y))^6 = 64 * (x-y)^6 := by ring
    have he3 : x*x^5 = x^6 := by ring
    rw [← he1, he3] at ht
    rw [he2] at hpow6
    omega

private theorem witness_sum {x y : ℕ} (hy : 0 < y) (hx : 768*y < x) :
    (witnesses x y).sum id = (x+y)^6 := by
  obtain ⟨h₁,h₂,h₃⟩ := descending hy hx
  unfold witnesses
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  simp only [id_eq]
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : y ≤ x)
  rw [Nat.add_sub_cancel_left]
  ring

private def base (t : ℕ) : ℕ := 480*t + 481

private theorem base_large (t : ℕ) : 768 * (120:ℕ)^6 < (base t)^6 := by
  have h := Nat.pow_le_pow_left (show 481 ≤ base t by unfold base; omega) 6
  exact (by decide : 768 * (120:ℕ)^6 < 481^6).trans_le h

private theorem witness_properties {a b : ℕ} (hb : 0 < b) (hab : a.Coprime b)
    (hc₁ : 12 ∣ b) (hc₂ : 40 ∣ b) (hLarge : 768*b^6 < a^6) :
    let x := a^6
    let y := b^6
    let S := witnesses x y
    S.card = 6-2 ∧ (∀ d : ℕ, (∀ a ∈ S, d ∣ a) → d = 1) ∧
      powerful (S.sum id) ∧ (∀ a ∈ S, 0 < a ∧ powerful a) := by
  dsimp only
  let x := a^6
  let y := b^6
  change (witnesses x y).card = 6-2 ∧
    (∀ d : ℕ, (∀ a ∈ witnesses x y, d ∣ a) → d = 1) ∧
    powerful ((witnesses x y).sum id) ∧ (∀ a ∈ witnesses x y, 0 < a ∧ powerful a)
  have hy : 0 < y := pow_pos hb _
  have hx := hLarge
  change 768*y < x at hx
  have hxy : y < x := by omega
  have hx0 : 0 < x := by omega
  obtain ⟨h₁,h₂,h₃⟩ := descending hy hx
  have hcop : x.Coprime y := by
    change (a^6).Coprime (b^6)
    exact (Nat.coprime_pow_left_iff (n := 6) (by decide) _ _).mpr
      ((Nat.coprime_pow_right_iff (n := 6) (by decide) _ _).mpr hab)
  have hcopX : (x-y).Coprime x := (Nat.coprime_self_sub_left hxy.le).mpr hcop.symm
  have hcopY : (x-y).Coprime y := (Nat.coprime_sub_self_left hxy.le).mpr hcop
  have hcopC : (x-y).Coprime 12 := hcopY.of_dvd_right (hc₁.trans (dvd_pow_self _ (by decide : 6 ≠ 0)))
  have hLast : ((x-y)^6).Coprime (12*x*y^5) := by
    rw [Nat.coprime_pow_left_iff (by decide)]
    exact (hcopC.mul_right hcopX).mul_right
      ((Nat.coprime_pow_right_iff (by decide) _ _).mpr hcopY)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold witnesses
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  · intro d hd
    exact Nat.eq_one_of_dvd_coprimes hLast
      (hd _ (by simp [witnesses])) (hd _ (by simp [witnesses]))
  · rw [witness_sum hy hx]
    exact power_powerful _
  · intro a ha
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨pow_pos (by omega : 0 < x-y) _, power_powerful _⟩
    · refine ⟨by positivity, ?_⟩
      simpa [x,y] using (mixed_powerful (a := a) (b := b) (c := 12)
        (i := 5) (j := 1) (by decide) hc₁)
    · refine ⟨by positivity, ?_⟩
      simpa [x,y] using (mixed_powerful (a := a) (b := b) (c := 40)
        (i := 3) (j := 3) (by decide) hc₂)
    · refine ⟨by positivity, ?_⟩
      simpa [x,y] using (mixed_powerful (a := a) (b := b) (c := 12)
        (i := 1) (j := 5) (by decide) hc₁)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hf := h 6 (by decide)
  let family : ℕ → Finset ℕ := fun t => witnesses ((base t)^6) ((120:ℕ)^6)
  have hStrict : StrictMono (fun t : ℕ => ((base t)^6 + (120:ℕ)^6)^6) := by
    intro m n hmn
    apply Nat.pow_lt_pow_left _ (by decide : 6 ≠ 0)
    apply Nat.add_lt_add_right
    apply Nat.pow_lt_pow_left _ (by decide : 6 ≠ 0)
    unfold base
    omega
  have hinj : Function.Injective family := by
    intro m n he
    apply hStrict.injective
    change (base m ^ 6 + (120:ℕ)^6)^6 = (base n ^ 6 + (120:ℕ)^6)^6
    have hSum (t : ℕ) : (family t).sum id = (base t ^ 6 + (120:ℕ)^6)^6 :=
      witness_sum (by decide) (base_large t)
    exact (hSum m).symm.trans ((congrArg (fun S : Finset ℕ => S.sum id) he).trans (hSum n))
  apply (Set.infinite_range_of_injective hinj) (hf.subset ?_)
  rintro _ ⟨t, rfl⟩
  have hcop : (base t).Coprime 120 := by
    have hEq : base t = 1 + (4*t+4)*120 := by unfold base; ring
    rw [hEq, Nat.coprime_add_mul_right_left]
    simp
  exact witness_properties (by decide) hcop (by decide) (by decide) (base_large t)
