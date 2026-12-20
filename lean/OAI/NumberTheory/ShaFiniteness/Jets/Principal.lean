module

public import OAI.NumberTheory.ShaFiniteness.Jets.SectionDivisor

/-!
# Principal divisors and kernel formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.FF

open OAI.NumberTheory.RankCircuits.EC Filter Divisor

variable {E : Geo} {f g : FF E} {P : Pt} {c : ℂ}
variable {D D' : Divisor}

/-- `f` is nonzero with associated divisor `D`. -/
def HasDiv (f : FF E) (D : Divisor) : Prop :=
  ∀ P, f.Jump P (D P)

lemma HasDiv.ne (h : f.HasDiv D) : f ≠ 0 := (h 0).ne

lemma HasDiv.unique (h : f.HasDiv D) (h' : f.HasDiv D') : D = D' :=
  Finsupp.ext fun P => (h P).unique (h' P)

lemma HasDiv.mul (h : f.HasDiv D) (k : g.HasDiv D') :
    (f*g).HasDiv (D+D') :=
  fun P => (h P).mul (k P)

lemma HasDiv.div (h : f.HasDiv D) (k : g.HasDiv D') :
    (f/g).HasDiv (D-D') :=
  fun P => (h P).div (k P)

lemma HasDiv.inv (h : f.HasDiv D) : f⁻¹.HasDiv (-D) := fun P => (h P).inv

lemma HasDiv.smul (h : f.HasDiv D) (hc : c ≠ 0) : (c • f).HasDiv D :=
  fun P => (h P).smul hc

lemma HasDiv.pow (h : f.HasDiv D) (n : ℕ) : (f ^ n).HasDiv (n • D) :=
  fun P => ((h P).pow n).congr (by simp)

section Ratio

variable {d : ℤ} {z : Z} {n m : Z → ℂ}

lemma ratio_ord (hn : E.T.Sec d z n) (hm : E.T.Sec d z m)
    (h : ∀ᶠ x in generic, f.eval (pr x) = n x / m x) (x) :
    f.ord (pr x) = meromorphicOrderAt (E.T.trace d z n x) 0 -
                   meromorphicOrderAt (E.T.trace d z m x) 0 := by
  rw [ord, meromorphicOrderAt_congr (trace_ratio f.germ_eval h d z x)]
  exact meromorphicOrderAt_div (hn.hol x).ana.meromorphicAt (hm.hol x).ana.meromorphicAt

lemma ratio_hasDiv (hn : Realizes E d z n D) (hm : Realizes E d z m D')
    (h : ∀ᶠ x in generic, f.eval (pr x) = n x / m x) :
    f.HasDiv (D - D') := by
  intro P
  rw [Jump, ← pr_up P, ratio_ord hn.sec hm.sec h, hn.order, hm.order,
    Finsupp.sub_apply]
  rfl


lemma exists_ratio (hn : E.T.Sec d z n) (hm : E.T.Sec d z m) (hne : m ≠ 0) :
    ∃ f : FF E, ∀ᶠ x in generic, f.eval (pr x) = n x / m x := by
  let s := {P : Pt | m P.up ≠ 0}
  have hs : s ∈ cofinite := up_generic.eventually (hm.generic_ne hne)
  let u := fun P : Pt => n P.up / m P.up
  have e (x) : u (pr x) = n x / m x := by
    simpa [u] using (hn.per.div hm.per).congr (pr_up (pr x))
  have hu : E.T.Ell s u := by
    apply Theta.ell_of_sections hn hm
    intro x hx
    have hx' := (hm.per.zero_iff (pr_up (pr x))).not.mp hx
    exact ⟨hx', ((eq_div_iff hx').mp (e x)).symm⟩
  refine ⟨ofEll hs hu, ?_⟩
  filter_upwards [show pr ⁻¹' s ∈ generic from preimage_mem_comap hs] with x hx
  exact (eval_ell hs hu (germ_ofEll hs hu) hx).2.trans (e x)

end Ratio

lemma principal (hne : f ≠ 0) :
    ∃ D, f.HasDiv D ∧ degree D = 0 ∧ abelSum D = 0 := by
  obtain ⟨s,hs,u,hu,h⟩ := f.rep_exists
  obtain ⟨d,z,n,m,hn,hm,hv⟩ := hu.sections
  have hgeneric : ∀ᶠ x in generic, f.eval (pr x) = n x / m x := by
    filter_upwards [show pr ⁻¹' s ∈ generic from preimage_mem_comap hs] with x hx
    rw [(eval_ell hs hu h hx).2]
    exact (eq_div_iff (hv x hx).1).mpr (hv x hx).2.symm
  have : Tendsto pr generic cofinite := tendsto_comap
  obtain ⟨x,hx,hx'⟩ := (hgeneric.and (this.eventually (generic_ne hne))).exists
  rw [hx, div_ne_zero_iff] at hx'
  obtain ⟨D,hD⟩ := Realizes.of_sec hn (fun k => hx'.1 (congrFun k x))
  obtain ⟨D',hD'⟩ := Realizes.of_sec hm (fun k => hx'.2 (congrFun k x))
  exact ⟨_, ratio_hasDiv hD hD' hgeneric, by simp [hD.deg, hD'.deg],
    by simp [hD.abel, hD'.abel]⟩

lemma exists_div (hne : f ≠ 0) : ∃ D, f.HasDiv D :=
  (principal hne).imp fun _ => And.left

lemma HasDiv.deg (h : f.HasDiv D) : degree D = 0 := by
  obtain ⟨_,hd,h',-⟩ := principal h.ne
  rwa [h.unique hd]

lemma HasDiv.abel (h : f.HasDiv D) : abelSum D = 0 := by
  obtain ⟨_,hd,-,h'⟩ := principal h.ne
  rwa [h.unique hd]

lemma eq_zero_of_regular (h : ∀ Q, f.Reg Q) (hp : f.Van P 1) : f = 0 := by
  by_contra ne
  obtain ⟨D,hd⟩ := exists_div ne
  have hD : 0 ≤ D := fun Q => (hd Q).van_iff.mp (h Q)
  obtain rfl := zero_of_degree hD hd.deg.le
  have := (hd P).van_iff.mp hp
  simp at this

lemma eq_constant (h : ∀ Q, f.Reg Q) (P) : f = constant (f.eval P) :=
  sub_eq_zero.mp (eq_zero_of_regular (fun Q => (h Q).sub (reg_constant ..)) (h P).peel)

lemma HasDiv.proportional (h : f.HasDiv D) (k : g.HasDiv D) :
    ∃ c : ℂ, c ≠ 0 ∧ f = c • g := by
  have r := h.div k
  rw [sub_self] at r
  refine ⟨_, (r 0).eval_ne, ?_⟩
  rw [smul_def, ← eq_constant (fun Q => (r Q).reg), div_mul_cancel₀ _ k.ne]

lemma HasDiv.normalized (h : f.HasDiv D) (k : g.HasDiv D) (hp : D P = 0)
    (he : f.eval P = g.eval P) : f = g := by
  obtain ⟨c,hc,rfl⟩ := h.proportional k
  rw [eval_smul, mul_eq_right₀ ((k P).congr hp).eval_ne] at he
  rw [he, one_smul]

lemma principal_exists_green (E : Geo) (hd : degree D = 0) (ha : abelSum D = 0) :
    ∃ f : FF E, f.HasDiv D ∧ ∀ w : World, ∃ c : ℝ, 0 < c ∧
      ∀ P, D P = 0 → w.v (f.eval P) = c * green E w D P := by
  let z := -(abelSum D⁺).up
  have hdeg : degree D⁺ = degree D⁻ := by
    rw [← sub_eq_zero, ← map_sub, posPart_sub_negPart, hd]
  have hab : abelSum D⁺ = abelSum D⁻ := by
    rw [← sub_eq_zero, ← map_sub, posPart_sub_negPart, ha]
  obtain ⟨n,hn⟩ := Realizes.exists_sec E _ (posPart_nonneg D) z (by simp [z])
  obtain ⟨m,hm⟩ := Realizes.exists_sec E _ (negPart_nonneg D) z (by simp [z, hab])
  rw [← hdeg] at hm
  obtain ⟨f,h⟩ := exists_ratio hn.sec hm.sec hm.ne
  refine ⟨f, by simpa using ratio_hasDiv hn hm h, ?_⟩
  intro w
  obtain ⟨a,ha,ea⟩ := hn.norm w
  obtain ⟨b,hb,eb⟩ := hm.norm w
  refine ⟨_, div_pos ha hb, ?_⟩
  intro P hp
  have hx : n P.up ≠ 0 := (hn.ne_iff _).mpr (by simp [hp])
  have hy : m P.up ≠ 0 := (hm.ne_iff _).mpr (by simp [hp])
  rw [← pr_up P, (eval_ratio f.germ_eval hn.sec hm.sec h hy).2, map_div₀,
    ← div_div_div_cancel_right₀ (E.weight_pos w (degree D⁺) z P.up).ne',
    ea _ hx, eb _ hy, mul_div_mul_comm, ← green_sub, posPart_sub_negPart]

lemma principal_exists (E : Geo) (hd : degree D = 0) (ha : abelSum D = 0) :
    ∃ f : FF E, f.HasDiv D :=
  (principal_exists_green E hd ha).imp fun _ => And.left

lemma normalized_exists (E : Geo) (hd : degree D = 0) (ha : abelSum D = 0)
    (hp : D P = 0) :
    ∃ f : FF E, f.HasDiv D ∧ f.eval P = 1 := by
  obtain ⟨f,h⟩ := principal_exists E hd ha
  have := ((h P).congr hp).eval_ne
  exact ⟨_, h.smul (inv_ne_zero this), by rw [eval_smul, inv_mul_cancel₀ this]⟩

lemma HasDiv.green_eq (h : f.HasDiv D) (w : World) :
    ∃ c : ℝ, 0 < c ∧ ∀ P, D P = 0 → w.v (f.eval P) = c * green E w D P := by
  obtain ⟨g,k,hg⟩ := principal_exists_green E h.deg h.abel
  obtain ⟨a,ha,ea⟩ := hg w
  obtain ⟨c,hc,rfl⟩ := h.proportional k
  exact ⟨_, mul_pos (w.v.pos hc) ha,
    fun P hp => by rw [eval_smul, map_mul, ea P hp, mul_assoc]⟩

end OAI.NumberTheory.ShaFiniteness.Jets.FF
