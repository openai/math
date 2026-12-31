module

public import OAI.NumberTheory.Langlands.Law.Classic

/-! # Master dominates every projected test -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Optim

open CategoryTheory.Langlands

open scoped Ac

variable {C A B K : Ac.{0}}

private def triangle {x y z w : C} (f : Mor x y) (h : Mor x w) (g : Mor z w) :
    PPObs C :=
  ⟨_,⟨_,y,f,0⟩,⟨_,_,h,g⟩⟩

variable [Abel B] [Measured B]

private theorem pay_triangle {x y z w : C} (f : Mor x y) (h : Mor x w) (g : Mor z w)
    (r : Rail C B) :
    (triangle f h g).pay r =
      gap ((r.wire.app x ≫ₐ r.right.map h).push (r.left.map f).ker)
        (r.right.map g).range := by
  rw [Mor.seq_push,Mor.gap_gc (r.right.map h)]
  unfold PPObs.pay Binder.cut triangle
  simp

variable {n : ℕ} {p : Fmt (Edge C) (Fin n)}
  (c : Gate.Form p) (q : Fmt A (Fin n))

private abbrev corner : PPObs (bx C A) :=
  triangle (Fmt.pair (BoxAc.box C A) c.red q) (Fmt.pair (BoxAc.box C A) c.bridge q)
    (Fmt.pair (BoxAc.box C A) c.blue q)

variable [Tensor A] [Tensor B]

include c in
private theorem test_eq (Z : AF (Edge C) B) (j : TFun A B) :
    project Z j ⟨n,p,q⟩ =
      project (run Z).left j ⟨n,c.red,q⟩ + project (run Z).right j ⟨n,c.blue,q⟩ +
        (corner c q).pay ((run Z).out j) := by
  refine (c.rank ((tensorBi B).pre Z j.toAF) q).trans ?_
  rw [tri.rk,corner,pay_triangle,Fmt.map_pair,Fmt.map_pair,Fmt.map_pair]
  rfl

variable [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
variable [Abel A] [Measured A] {j : TFun A B} {k : TFun A K}
variable {M N : AF C A} {Z : AF (Edge C) B} {Y : AF (Edge C) K}

public theorem Master.max (h : Master M N Z j) (g : Contest M N Y k) :
    project Y k ≤ project Z j := by
  rintro ⟨n,p,q⟩
  obtain ⟨c⟩ := Gate.form p
  rw [test_eq c q,test_eq c q,h.left,h.right,g.left,g.right]
  exact add_le_add_right (h.pay_max g _) _

end OAI.NumberTheory.Langlands.Law.Optim

/-!
## Actors in a stage

Stage is a step, extension is by reindexing; actors are edge diagrams with
sides coming, up to iso, from battery amplifications. At any stage can
extend and have one actor that dominates all simultaneous tests vs all
actors of that stage (from classic optimum).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Law.Optim

open scoped Ac

variable {C A B : Ac.{0}} [Tensor A] [Tensor B] [Abel A] [Abel B] [Measured A] [Measured B]

def Echo (M F : AF C A) :=
  ∃ W, len A W = 1 ∧ Nonempty (AI F (amp M W))

theorem Echo.post {M F : AF C A} (h : Echo M F) (j : TFun A B) (hj : j.toAF.Scales 1) :
    Echo (M.seq j.toAF) (F.seq j.toAF) := by
  obtain ⟨W,w,⟨e⟩⟩ := h
  exact ⟨j W,(hj.len_eq _).trans w,⟨(e.post _).trans (amp.post _ _ j).symm⟩⟩

structure Voice (M N : AF C A) (Z : AF (Edge C) A) : Prop where
  left : Echo M (run Z).left
  right : Echo N (run Z).right

theorem Voice.post {M N : AF C A} {Z : AF (Edge C) A} (h : Voice M N Z)
    (j : TFun A B) (hj : j.toAF.Scales 1) :
    Voice (M.seq j.toAF) (N.seq j.toAF) (Z.seq j.toAF) :=
  ⟨h.left.post j hj,h.right.post j hj⟩

variable {M N : AF C A}

theorem Echo.eq [TensorMeasured B] {j : TFun A B} (hj : j.toAF.Scales 1)
    {F : AF C B} (h : Echo (M.seq j.toAF) F) :
    project F j = own M := by
  obtain ⟨W,w,⟨e⟩⟩ := h
  rw [project,observe_iso e (.refl _), observe_battery _ _ w]
  exact observe_post M (.id _) hj

theorem Voice.contest [TensorMeasured B] {Z : AF (Edge C) B} {j : TFun A B}
    (hj : j.toAF.Scales 1) (h : Voice (M.seq j.toAF) (N.seq j.toAF) Z) :
    Contest M N Z j :=
  ⟨hj,h.left.eq hj,h.right.eq hj⟩

variable [TensorMeasured A]

theorem Voice.home {Z : AF (Edge C) A} (h : Voice M N Z) :
    Contest M N Z (.id A) :=
  Voice.contest (AF.scales_id _) h

variable [Serre.Available.{0}] {I J : Type} {U : UFrame I} {V : UFrame J}

abbrev send (U : UFrame I) (M : AF C A) := M.seq (U.rankedDiag A)

abbrev Actor (M N : AF C A) (Z : AF (Edge C) (Step U A)) :=
  Voice (send U M) (send U N) Z

variable {Z : AF (Edge C) (Step U A)}

theorem actor {W : Step U A} (t : AT (M.seq (via U W)) (N.seq (via U W)))
    (w : len _ W = 1) : Actor M N (track t) :=
  ⟨⟨W,w,⟨.refl _⟩⟩,⟨W,w,⟨.refl _⟩⟩⟩

theorem Actor.back (h : Actor M N Z) : Contest M N Z (U.rankedDiagT A) :=
  Voice.contest (U.rankedDiag_scales A) h

theorem Actor.reindex (h : Actor M N Z) (r : V.Reindex U) :
    Actor M N (Z.seq (r.ranked _)) := by
  unfold Actor send
  rw [← r.rankedDiag_seq]
  exact Voice.post h (r.rankedT _) (r.ranked_scales _)

/-- Value of a test in the current stage. -/
abbrev val {n : ℕ} (p : Fmt C (Fin n)) (Z : AF C A) (q : Fmt A (Fin n)) :=
  (p.map Z).value q

theorem val_reindex {n : ℕ} (p : Fmt C (Fin n)) (r : V.Reindex U)
    (Z : AF C (Step U A)) (q : Fmt (Step U A) (Fin n)) :
    val p (Z.seq (r.ranked _)) (q.map (r.ranked _)) = val p Z q :=
  congrFun (observe_post Z (.id _) (j := r.rankedT _) (r.ranked_scales _)) ⟨_,p,q⟩

omit [Serre.Available] [Tensor A] [Tensor B] [TensorMeasured A] in
theorem size_map {j : AF A B} (hj : j.Scales 1) {n : ℕ} (q : Fmt A (Fin n)) :
    (q.map j).size = q.size :=
  congrArg₂ (· + ·) (hj.len_eq q.src) (hj.len_eq q.tgt)

omit [Tensor A] [TensorMeasured A] in
theorem size_reindex {n : ℕ} (r : V.Reindex U) (q : Fmt (Step U A) (Fin n)) :
    (q.map (r.ranked _)).size = q.size :=
  size_map (r.ranked_scales _) q

end OAI.NumberTheory.Langlands.Law.Optim
