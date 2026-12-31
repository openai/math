module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Shift
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window

/-!
# Full ghost

Ghostliness for queries follows from the same graded cost rule,
here directly via the explicit polynomial. The spread in radius
is the same as with Verschiebung, in the other direction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
  {A D : Node p} {k l : ℕ} {R : ℝ} {f g : Image}

variable {S : Type} [CommRing S]

def formula (j : ℕ) (x : Stack p (j+1) S) :=
  ∑ i : Fin (j+1), (p:S)^i.val * x.coeff i ^ p^(j-i.val)

private lemma formula_of (j : ℕ) (x : WittVector p S) :
    formula j (Stack.of p _ x) = WittVector.ghostComponent j x := by
  rw [WittVector.ghostComponent_apply,aeval_wittPolynomial,← Fin.sum_univ_eq_sum_range]
  simp [formula]

def spectral (j : ℕ) : Stack p (j+1) S →+* S where
  toFun := formula j
  map_zero' := by rw [← map_zero (Stack.of p _), formula_of,map_zero]
  map_one' := by rw [← map_one (Stack.of p _), formula_of,map_one]
  map_add' x y := by
    obtain ⟨_,rfl⟩ := Stack.surj p _ x
    obtain ⟨_,rfl⟩ := Stack.surj p _ y
    rw [← map_add,formula_of,formula_of,formula_of,map_add]
  map_mul' x y := by
    obtain ⟨_,rfl⟩ := Stack.surj p _ x
    obtain ⟨_,rfl⟩ := Stack.surj p _ y
    rw [← map_mul,formula_of,formula_of,formula_of,map_mul]

lemma spectral_of (j : ℕ) (x : WittVector p S) :
    spectral j (Stack.of p _ x) = WittVector.ghostComponent j x :=
  formula_of ..

lemma spectral_map (j : ℕ) {T : Type} [CommRing T] (r : S →+* T) (x : Stack p (j+1) S) :
    spectral j (Stack.map p _ r x) = r (spectral j x) := by simp [spectral,formula]

lemma spectral_teich (p : ℕ) [Fact p.Prime] (j : ℕ) (x : S) :
    spectral j (Stack.teich p _ x) = x ^ p^j := by
  rw [← Stack.of_teichmuller,spectral_of,WittVector.ghostComponent_teichmuller]

def pulse (j : ℕ) : Stack p (j+1) S →+ Stack p 1 S :=
  (Stack.start.symm.toRingHom.comp (spectral j)).toAddMonoidHom

lemma pulse_eq (j : ℕ) (x : Stack p (j+1) S) :
    pulse j x = Stack.teich p 1 (spectral j x) := Stack.start_symm ..

lemma pulse_bill (j : ℕ) (x : Stack p (j+1) A.s) (b) :
    pulse j (biller A _ b x) = biller A 1 (b * p^j) (pulse j x) := by
  simp [pulse_eq,biller,times,spectral_teich,← pow_mul,mul_comm (p^j) b]

lemma cost_power {P : ℝ → S → Prop} (g : GradedCost P)
    {a x} (h : P a x) (n : ℕ) : P (n • a) (x^n) := by
  induction n with
  | zero => simpa using g.one
  | succ n ih => rw [pow_succ,succ_nsmul]; exact g.mul ih h

namespace Hub

variable (H)

lemma spectral_sharp (j : ℕ) {u M s} (h : Hot A R u M s)
    (k : M * R ≤ depthBudget p A.n) :
    Sends (H.query A (j+1) R (sharp u s)) (H.q A (lit p R (sharp u s) j)) (spectral j) := by
  intro m v hv
  refine hv.yields (hv.cyl.map _) ?_
  intro c a
  have b := (H.bill_iff h).mpr (((H.valid h k).weave _).sees.mp a)
  have g := H.graded u c.x k
  let summand (i : Fin (j+1)) :=
    (fun _ => (p:A.s)^i.val) * (fun t => (v (c.draw t)).coeff i)^p^(j-i.val)
  have e : ∀ i, H.cost A c.x R u M (p^j • s) (summand i) := by
    intro i
    have z := g.mul (H.cost_c ((p:A.s)^i.val)) (cost_power g (b i) (p^(j-i.val)))
    rw [zero_add,← mul_smul,← pow_add,Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.isLt)] at z
    exact z
  have t := g.sum Finset.univ (fun i _ => e i)
  rw [cost,nsmul_eq_mul,Nat.cast_pow,ite_eq_left (hot_spread h _)] at t
  rw [lit_sharp]
  refine (congrArg (Sees _ _) (funext fun i => ?_)).mp t
  rw [Finset.sum_apply]
  rfl

lemma spectral_query (j : ℕ) (hr : 0 < R) (hf : Beam f) :
    ∀ᶠ A in big p,
      Sends (H.query A (j+1) R f) (H.q A (lit p R f j)) (spectral j) := by
  induction hf with
  | sharp hu hs =>
    filter_upwards [hot hr hu hs] with A k
    obtain ⟨_,a,b⟩ := k
    exact H.spectral_sharp j a b
  | sup a b i j' =>
    filter_upwards [H.ev_valid hr a,H.ev_valid hr b,i,j'] with A u v k t
    have w := u.sup v
    intro m x hx
    have fit := w.fit j
    rw [lit_sup] at fit
    rw [lit_sup,(H.glass _).sup_window (u.fit _) (v.fit _) fit,Model.read_sup]
    refine ⟨k m (hx.mono (u.mono w ?_)), t m (hx.mono (v.mono w ?_))⟩
    · intro i
      rw [film,film,lit_sup]
      exact .of_forall fun _ => le_max_left ..
    intro i
    rw [film,film,lit_sup]
    exact .of_forall fun _ => le_max_right ..

lemma pulse_query (j : ℕ) (hr : 0 < R) (hf : Beam f) :
    ∀ᶠ A in big p,
      Sends (H.query A (j+1) R f) (H.query A 1 R (spread p j f)) (pulse j) := by
  filter_upwards [H.ev_valid hr (hf.slide _), H.spectral_query j hr hf]
    with A (v : Valid H A R (spread p j f)) h m x hx
  rw [read_one,(v.sheet _).grade]
  simp only [film,spread_lit,Fin.val_zero,zero_add,pulse_eq,top,Stack.head_teich]
  exact h m hx

open scoped Classical

lemma tape_pulse (j : ℕ) (hr : 0 < R) (hf : Tent f) :
    ∀ᶠ A in big p, Sends (H.tape (j+1) R f A)
      (H.tape 1 R (spread p j f) A) (pulse j) := by
  obtain ⟨s,rfl⟩ := hf.encode p
  obtain ⟨t,a,b⟩ := (((H.good 1 hr (hf.slide _)).plays _ (wide_peak p j s)).and
    ((H.good (j+1) hr hf).plays s rfl)).exists
  filter_upwards [a,b,H.ev_uses hr ((s.heat t).widen p j),H.ev_uses hr (s.heat t),
    (eventually_all_finite (s.heat t).rows.finite_toSet).mpr
      (fun r _ => H.pulse_query j hr r.beam)] with A i z u v h
  rw [spread,i,strip,widen_heat,z]
  apply Sends.loosen
  apply v.sends
  intro r k m x hx
  simp only [Function.comp_apply,pulse_bill]
  exact u.speak (r := r.widen p j) (Finset.mem_image_of_mem _ k) (h r k m hx)

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
