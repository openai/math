module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Length

/-!
# Verschiebung

Spread the input tape in radius and multiply the shifts in its
presentation by a power of p; then bills and grades align.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
  {A D : Node p} {k l : ℕ} {R : ℝ} {f g : Image}

open scoped Classical

def Row.widen (p j : ℕ) (r : Row) : Row :=
  ⟨r.k * p^j, spread p j r.f, r.beam.slide _⟩

def Sheetlet.widen (p j : ℕ) (s : Sheetlet) : Sheetlet :=
  s.map (Row.widen p j) fun _ h => by simp [Row.widen,h]

lemma wide_peak (p) [Fact p.Prime] (j) (s : Sheetlet) :
    peak p (s.widen p j) = spread p j (peak p s) := by
  have e r : (Row.widen p j r).quotation p = spread p j (r.quotation p) := by
    have h := spread_rate p j (fee p r.k)
    have c : (p:ℝ)^j * fee p r.k = fee p (r.k * p^j) := by
      unfold fee; push_cast; ring
    rw [c] at h
    exact congrArg (spread p j r.f + ·) h.symm
  ext x
  rw [spread,slide_apply]
  refine eq_of_forall_le_iff fun y => ?_
  simp only [le_peak,Sheetlet.widen,Sheetlet.map,Finset.mem_image,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,e]
  rfl

lemma widen_heat (p j) (s : Sheetlet) (t) :
    (s.widen p j).heat t = (s.heat t).widen p j := by
  apply Sheetlet.ext
  simp only [Sheetlet.widen,Sheetlet.map,Sheetlet.heat,Finset.image_image]
  rfl

lemma spreads (p i j : ℕ) (f) : spread p i (spread p j f) = spread p (i+j) f := by
  simp [spread,slide_slide,fee,add_mul,add_comm]

lemma spread_lit (p : ℕ) (R f j i) :
    lit p R (spread p j f) i = lit p R f (i+j) := by
  rw [lit,lit,spreads]

lemma move_cap (hf : Cap A k f) (l : ℕ) :
    Cap A l (slide (((l:ℝ) - k) * Real.log p) f) := by
  refine (hf.slide _).mono le_rfl (le_of_eq ?_)
  have hp := (Nat.Prime.pos Fact.out : 0 < p)
  rw [sub_mul,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity)]
  unfold purse stackBudget; field_simp

lemma shift_cap (hf : Cap A l f) (h : k ≤ l) :
    Cap A k (spread p (l-k) f) := by
  rw [spread,fee,Nat.cast_sub h,← neg_mul,neg_sub]
  exact move_cap hf k

def later (h : k ≤ l) (i : Fin k) : Fin l := ⟨i+(l-k),by omega⟩

lemma lead_shift (h : k ≤ l) {i} {x : Stack p k A.s} {a} (t : Lead i x a) :
    Lead (later h i) (Stack.shift h x) a := by
  rw [lead_iff] at *
  refine ⟨fun j hj => ?_, by simpa [later,Stack.coeff_shift] using t.2⟩
  rw [Stack.coeff_shift]
  split
  · refine t.1 _ ?_
    simp only [Fin.lt_def,later] at *
    omega
  · rfl

lemma shift_bill (h : k ≤ l) (x : Stack p k A.s) (b) :
    Stack.shift h (biller A k (b * p^(l-k)) x) =
      biller A l b (Stack.shift h x) := by
  ext i
  rw [Stack.coeff_shift,coeff_biller,Stack.coeff_shift]
  split
  · rename_i t
    simp [coeff_biller,amount,← pow_mul,mul_assoc,← pow_add,Nat.add_sub_of_le t]
  · rw [map_zero]

namespace Hub

lemma query_shift (h : k ≤ l)
    (u : Valid H A R (spread p (l-k) f)) (v : Valid H A R f) :
    Sends (H.query A k R (spread p (l-k) f)) (H.query A l R f) (Stack.shift h) := by
  intro m x hx
  refine v.read.mpr fun i => ?_
  simp only [Stack.coeff_shift]
  by_cases t : l-k ≤ i.val
  · have a := u.read.mp hx ⟨i-(l-k),by omega⟩
    simpa [film,spread_lit,t,Nat.sub_add_cancel] using a
  · simp only [dite_eq_right t]
    exact m.read_const _ _

variable (H)

lemma tape_shift (h : k ≤ l) (hr : 0 < R) (hf : Tent f) :
    ∀ᶠ A in big p, Sends (H.tape k R (spread p (l-k) f) A)
      (H.tape l R f A) (Stack.shift h) := by
  obtain ⟨s,rfl⟩ := hf.encode p
  obtain ⟨t,a,b⟩ := (((H.good k hr (hf.slide _)).plays _ (wide_peak p (l-k) s)).and
    ((H.good l hr hf).plays s rfl)).exists
  filter_upwards [a,b,H.ev_uses hr ((s.heat t).widen p (l-k)),H.ev_uses hr (s.heat t)]
    with A i j u v
  rw [spread,i,j,strip,widen_heat]
  apply Sends.loosen
  apply u.sends
  intro _ z m x hx
  have ok := u.valid _ z
  obtain ⟨r,c,rfl⟩ := Finset.mem_image.mp z
  simp only [Row.widen,Function.comp_apply,shift_bill]
  exact v.speak c (query_shift h ok (v.valid _ c) m hx)

lemma shift [EmMetricTheorem] (h : k ≤ l) (hf : Cap A l f) :
    Pulls (H.display A k (spread p (l-k) f)) (H.display A l f) (Stack.shift h) := by
  have sf := shift_cap hf h
  refine pulls_iff.mpr (em_eq_of_rk (Sends.pull ?_ (H.profile sf).floor) ?_).symm
  · obtain ⟨u,a,b,-⟩ := approx hf
    have c n : ProperTent A k (spread p (l-k) (u n)) :=
      ⟨(b n).tent.slide _,shift_cap (b n).cap h⟩
    refine sends_limit _ (H.display_limit (a.slide _) c) (H.display_limit a b) fun n =>
      H.descends (c n) (b n) _ fun _ hr => ?_
    filter_upwards [H.tape_shift h hr (b n).tent] with _ s e
    exact ⟨_,s,fun _ _ t => by rw [e.stack_iff] at *; rw [Stack.map_shift,Stack.map_shift,t]⟩
  rw [← sum_front,← sum_front (pull ..)]
  refine Finset.sum_le_sum fun i _ => rk_strictMono.monotone ?_
  have e : front (H.display A k (spread p (l-k) f)) i = front (H.display A l f) (later h i) := by
    rw [(H.profile sf).grade,(H.profile hf).grade, scene,spreads]
    rfl
  rw [e]
  refine le_by fun _ _ t => ?_
  obtain ⟨_,a,z⟩ := read_front.mp t
  exact read_front.mpr ⟨_,(read_pull.mp a).2,fun j => lead_shift h (z j)⟩

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
