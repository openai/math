module

public import OAI.NumberTheory.Langlands.DG.Cofiber
public import OAI.NumberTheory.Langlands.Price.Mass
public import OAI.NumberTheory.Langlands.Price.SeqConv
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Cuts
public import OAI.NumberTheory.Langlands.DMapSummit
public import OAI.NumberTheory.Langlands.DG.SeqPost

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section EdgeCost

variable {S : DGCat.{0}} [Stable S] (P : Price S.triCat)
  {K : Shape} {x y z : Diag K S}
  {i j : K.Obj} {a : K.edge i j} (u : K.Arrow a)

@[instance_reducible]
def select (u : K.Arrow a) : arrow.Hom K :=
  .ofMarked (arrow.raw u) (fun _ h => h.elim)

omit [Stable S] in
private lemma arm_eq (x : Diag K S) {b : K.edge i j} (v : K.Arrow b) (w : a = b) :
    x.arm u = x.arm v := by subst w; rfl

omit [Stable S] in
lemma select_arr (x : Diag K S) :
    (((select u).pull S).obj x).arr = x.arm u :=
  ((select u).pull_arm x _).trans (arm_eq _ x _ (arrow.raw_gen u))

@[instance_reducible]
def defect (u : K.Arrow a) (S : DGCat.{0}) [Stable S] : Strict (K ⤇ S) S :=
  (arrow.cofiber S).comp ((select u).pull S)

lemma cost_defect (x : Diag K S) : P.cost (x.arm u) = P.mass ((defect u S).obj x) := by
  rw [← select_arr]
  exact P.cost_eq (arrow.cofiber_tri _)

lemma edge_cost (t : (K ⤇ S).triCat.ext x y z) :
    P.cost (z.arm u) ≤ P.cost (x.arm u) + P.cost (y.arm u) := by
  rw [cost_defect,cost_defect,cost_defect]
  exact P.mass_triangle_right (t.map (defect u S).exact)

lemma summable_cone (t : (K ⤇ S).triCat.ext x y z)
    {i j : ℕ → K.Obj} {a : ∀ n, K.edge (i n) (j n)} (e : ∀ n, K.Arrow (a n))
    (hx : Summable fun n => P.cost (x.arm (e n))) (hy : Summable fun n => P.cost (y.arm (e n))) :
    Summable fun n => P.cost (z.arm (e n)) :=
  Summable.of_nonneg_of_le (fun _ => P.cost_nonneg _) (fun n => edge_cost P (e n) t) (hx.add hy)

lemma summable_iso {X Y : ℕ → S.Obj} (f : ∀ n, X n ⟶ Y n) (i : ∀ n, IsIso (f n)) :
    Summable fun n => P.cost (f n) :=
  summable_zero.congr (fun n => (P.cost_isIso (f n)).symm)

end EdgeCost

section Echo

variable {B : SealBase} {s : Seal B} {m : Seal.Mode} {D : DGCat.{0}} [Stable D]
    {F : Enh s.S D} (c : ∀ i, m.Complete (s.price i)) (e : s.Echo m F) {i : B.I}

include c e

/-- Echo sends the colimit cocones of summits. The error sequence (the cone)
is itself a summit of vanishing mass: cost estimate via exactness of taking
the defect at an edge, and convergence because the price is complete. -/
theorem sends_up (a : m.up)
    {x y : Diag seq s.S} (h : (s.price i).SeqSummit x)
    {f : x ⟶ y} (w : seq.IsColim f) : seq.IsColim ((F.post seq).h.map f) := by
  obtain ⟨z,g,t⟩ := (seq ⤇ s.S).triCat.cone f
  apply (seq.isColim_iff ((F.post seq).exact t)).mpr
  have k := (Price.SeqSummit.conv_iff h ((c i).direct a)).mpr w
  obtain ⟨_,n⟩ := (Price.seqConv_iff t).mp k
  have cy := summable_iso (s.price i) y.step w.isConst
  exact ⟨w.isConst.comp F,e.up a i z
    ⟨n.bounded,summable_cone (s.price i) t.ext seq.arrow_gen h.summable cy⟩ n.small⟩

lemma send_up (a : m.up) {x : Diag arrow (seq ⤇ s.S)} (h : Up (s.price i) x) :
    seq.IsColim ((F.post seq).comp x).arr := by
  rw [arr_comp]
  exact sends_up c e a h.1 h.2

theorem sends_down (a : m.down)
    {x y : Diag twr s.S} (h : (s.price i).TwrSummit x)
    {f : y ⟶ x} (w : twr.IsLim f) : twr.IsLim ((F.post twr).h.map f) := by
  obtain ⟨z,g,t⟩ := (twr ⤇ s.S).triCat.cone f
  apply (twr.isLim_iff' ((F.post twr).exact t)).mpr
  have k := (Price.TwrSummit.conv_iff h ((c i).inverse a)).mpr w
  obtain ⟨_,n⟩ := (Price.twrConv_cone t).mp k
  have cy := summable_iso (s.price i) y.back w.isConst
  exact ⟨w.isConst.comp F,e.down a i z
    ⟨n.bounded,summable_cone (s.price i) t.ext twr.arrow_gen cy h.summable⟩ n.small⟩

lemma send_down (a : m.down) {x : Diag arrow (twr ⤇ s.S)} (h : Down (s.price i) x) :
    twr.IsLim ((F.post twr).comp x).arr := by
  rw [arr_comp]
  exact sends_down c e a h.1 h.2

end Echo

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
