module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Network
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Calibrated
import OAI.NumberTheory.Langlands.EN.CapBasic

/-! # Basic trade and preservation rules for the relay -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT

variable {G : Geo finiteKit} {A : L} {x y z : State G A}

lemma Maintains.refl (x : State G A) : Maintains x x :=
  fun _ _ _ => le_rfl

lemma Maintains.trans (h : Maintains x y) (k : Maintains y z) : Maintains x z :=
  fun B f w => (h B f w).trans (k B f w)

lemma Maintains.emit (h : Maintains x y) {B : AL} {f w} (hy : Emit B f y w) : Emit B f x w :=
  disp_eq_zero.mp <| le_antisymm ((h B f w).trans_eq hy.disp_zero) (disp_nonneg ..)

lemma Maintains.sees (h : Maintains x y) {B : AL} {r : Em G B} {f} (hy : Sees r y f) :
    Sees r x f :=
  h.emit hy

lemma Maintains.actual (h : Maintains x y) {d Q} (hy : Actual y d Q) : Actual x d Q :=
  fun t ht => h.emit (hy t ht)

lemma Maintains.low (h : Maintains x y) {b} (hy : LowAll y b) : LowAll x b :=
  fun B f => h.emit (hy B f)

lemma Strengthens.refl (x : State G A) : Strengthens x x :=
  ⟨.refl _,0,fun {_} _ {_} _ => by rw [add_zero]⟩

lemma Strengthens.trans (h : Strengthens x y) (k : Strengthens y z) : Strengthens x z := by
  obtain ⟨a,ha⟩ := h.error
  obtain ⟨b,hb⟩ := k.error
  refine ⟨h.maint.trans k.maint, b+a, fun {_} w {_} low => (ha w low).trans ?_⟩
  rw [← add_assoc]
  exact add_le_add (hb w low) le_rfl

namespace Network

variable {ι : Type} {N : Network ι}

lemma Offer.top (N : Network ι) : N.Offer ⊤ 0 := by
  refine ⟨fun _ => ∅, fun _ => ⟨Set.finite_empty, by simp⟩, ?_,
    fun _ _ _ y _ _ _ _ => ⟨y, .refl _, by simp [Actual], by rw [add_zero]⟩⟩
  intro i
  funext m; simp [allTests]

lemma Offer.add {C D a b} (h : N.Offer C a) (k : N.Offer D b) :
    N.Offer (C ⊓ D) (a+b) := by
  obtain ⟨Q,hs,he,h⟩ := h
  obtain ⟨P,ks,ke,k⟩ := k
  refine ⟨fun i => Q i ∪ P i, fun i => ⟨(hs i).finite.union (ks i).finite,
    fun t ht => ht.elim ((hs i).reads t) ((ks i).reads t)⟩, ?_, ?_⟩
  · intro i
    funext m; simp [he,ke,allTests,or_imp,forall_and]
  · intro X draw x y lx act ly sy
    obtain ⟨z,sz,az,c⟩ := h X draw x y lx (fun i t ht => act i t (.inl ht)) ly sy
    obtain ⟨w,sw,aw,c'⟩ := k X draw x z lx (fun i t ht => act i t (.inr ht))
      (sz.maint.low ly) (sz.trans sy)
    exact ⟨w, sw.trans sz, fun t ht => ht.elim (sw.maint.actual az t) (aw t),
      by rw [← add_assoc]; exact c'.trans (add_le_add c le_rfl)⟩

lemma market (N : Network ι) : Market N.web := ⟨.top _,Offer.add⟩

lemma Law.emit (h : N.Law) {x : N.Candidates A} {B : AL}
    {f} {y : N.Candidates B.lab} (e : ∀ i, Emit B f (x i) (y i)) :
    Emit B f (N.send x) (N.send y) :=
  disp_eq_zero.mp <| le_antisymm (h.disp_le x B f y (fun i => (e i).disp_zero.le)) (disp_nonneg ..)

lemma Law.sees_shade (h : N.Law) {x : N.Candidates A} {B : AL}
    {f} {p} (hp : Reg p) (e : ∀ i, Sees ((N.src i).shade B p) (x i) f) :
    Sees (N.dst.shade B p) (N.send x) f := by
  rw [Sees, ← h.shade B hp]
  exact h.emit e

set_option backward.isDefEq.respectTransparency.types false in
lemma calibrate (h : N.Law) (nonneg : 0 ≤ N.δ) (m : ∀ i, Meter (N.b i)) :
    Calibrated N.web := by
  refine ⟨m, N.market, nonneg, ?_⟩
  intro p hp _ X x s hx
  obtain ⟨B,e,d,_,he⟩ := hx.cyl.code
  let : ∀ i, Meter (N.web.B i) := m
  refine ⟨fun i => {test ((N.b i).shade B p) (e ∘ x)}, fun i =>
    ⟨Set.finite_singleton _, ?_⟩, ?_, ?_⟩
  · rintro t (rfl : t = _)
    exact (hx.map e).mono (Set.subset_univ _)
  · intro i
    funext M
    change M.Tap p x = _
    rw [M.tap_iff_code hp e d he]
    simp only [allTests,Set.mem_singleton_iff,forall_eq]
    rfl
  · intro A draw z y _ act _ sy
    refine ⟨y,.refl _,?_,by rw [add_zero]⟩
    rintro t (rfl : t = _)
    exact sy.maint.sees (h.sees_shade hp.reg (fun i => act i _ rfl))

end Network
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
