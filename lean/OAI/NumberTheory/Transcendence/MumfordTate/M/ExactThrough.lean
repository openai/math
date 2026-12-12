module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactReturn
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactPull
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactOrigin

/-!
# Power pullback on paths
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)

open AlgebraicGeometry MeasureET ArithKit Site EtSite

section
variable {S : Site} {x y z : S.pt}

lemma cancel_tail (t : S.FPath y z) {a b : S.FPath x y}
    (e : a.trans t = b.trans t) : a = b := by
  have w := congrArg (fun p => p.trans t.symm) e
  simpa only [FPath.trans_assoc,FPath.trans_symm,FPath.trans_refl] using w

end

section
variable {S T : Site} (f : Geom S T) {x y z : S.pt} {t : T.pt}

def viaPath (u : T.FPath t (f x)) (a : S.FPath x y) := u.trans (f.sendPath a)

lemma via_trans (u : T.FPath t (f x)) (a : S.FPath x y) (b : S.FPath y z) :
    viaPath f u (a.trans b) = (viaPath f u a).trans (f.sendPath b) := by
  simp only [viaPath, Geom.sendPath_trans,FPath.trans_assoc]

def viaLoop (u : T.FPath t (f x)) : S.FPath x x →* T.FPath t t where
  toFun a := (viaPath f u a).trans u.symm
  map_one' := by
    change (viaPath f u (.refl x)).trans u.symm = .refl t
    simp [viaPath]
  map_mul' a b := by
    rw [FPath.mul_def,FPath.mul_def, ← FPath.trans_assoc, via_trans]
    simp [viaPath,FPath.trans_assoc]

lemma via_loop (u : T.FPath t (f x)) (a : S.FPath x x) (p : S.FPath x y) :
    viaPath f u (a.trans p) = (viaLoop f u a).trans (viaPath f u p) := by
  simp [viaPath,viaLoop,Geom.sendPath_trans,FPath.trans_assoc]

lemma viaLoop_continuous (u : T.FPath t (f x)) : Continuous (viaLoop f u) :=
  FPath.continuous_trans.comp ((FPath.continuous_trans.comp
    (continuous_const.prodMk f.continuous_sendPath)).prodMk continuous_const)

end

section

open CategoryTheory

lemma arch_square [EtaleAnFacts] {X : Scheme} {S : Type} [TopologicalSpace S]
    (f g : C(S,X.pt ℂ))
    (j : ∀ s, EtEmbedding (Arch.via f s) (Arch.via g s))
    (hj : ∀ s, (j s).hom = RingHom.id ℂ)
    {s t} (p : πpath s t) :
    (Arch.path f p).trans (j t).path = (j s).path.trans (Arch.path g p) := by
  have e : f = g := ContinuousMap.ext fun s => by
    have w := (j s).comm
    erw [hj,Sp.map_id,Category.id_comp] at w
    ext : 1; exact w
  subst g
  have q (s) : j s = .id _ := EtEmbedding.ext (hj s)
  simp [q]

lemma arch_square' [EtaleAnFacts] {X Y : Scheme} {S T : Type}
    [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S,X.pt ℂ)) (g : C(T,Y.pt ℂ)) (a : C(S,T)) (b : X ⟶ Y)
    (j : ∀ s, EtEmbedding (EtSite.map b (Arch.via f s)) (Arch.via g (a s)))
    (hj : ∀ s, (j s).hom = RingHom.id ℂ)
    {s t} (p : πpath s t) :
    ((EtSite.map b).sendPath (Arch.path f p)).trans (j t).path =
    (j s).path.trans (Arch.path g (p.map a)) := by
  rw [Arch.sendPath_path, Arch.path_map]
  exact arch_square ⟨_, b.continuous_pt.comp f.continuous⟩ (g.comp a) j hj p

end

namespace Power

variable {B C : L.Base} {e : ℕ} (h : Power B C e)

/-- The map on geometric points and finite étale paths. -/
abbrev forward := spMap h.algebra

def bridge {u : TracePt B.line} {v : TracePt C.line}
    (f : u.Ω →+* v.Ω) (hx : f u.x ^ e = v.x) :
    EtEmbedding (h.forward u.geo) v.geo :=
  .ofRing f (v.hom_ext _ (by
    change f ((OverPoint.push u.geo (Sp.map h.algebra)).rv C.line.t) = _
    rw [OverPoint.rv_push, RingHom.comp_apply, h.algebra_t,map_pow,u.rv_geo_t,map_pow]
    exact hx))

def leg (x : B.plane) : EtEmbedding (h.forward (cx B x).geo) (cx C (h.map x)).geo :=
  h.bridge (.id ℂ) rfl

def baseEmbed :
    EtEmbedding (h.forward (point B)) (cx C (h.map B.anchor)).geo :=
  (h.leg B.anchor).comp ((kit B).complex.embedding.push (Sp.map h.algebra))

def canonical : h.Over :=
  ⟨h.algebra,h.algebra_t,h.baseEmbed,rfl⟩

variable [EtaleAnFacts]

lemma leg_square {x y : B.plane} (p : πpath x y) :
    (h.forward.sendPath (anPath B p)).trans (h.leg y).path =
      (h.leg x).path.trans (anPath C (p.map h.map)) :=
  arch_square' (planeMap B) (planeMap C) h.map (Sp.map h.algebra) h.leg (fun _ => rfl) p

def follow {x : (EtSite (Sp B.line.R)).pt} (a : EtPath (point B) x) :
    EtPath (point C) (h.forward x) :=
  viaPath h.forward h.canonical.toAnchor a

def loopMap : Γ B →* Γ C := viaLoop h.forward h.canonical.toAnchor

lemma continuous_loopMap : Continuous h.loopMap :=
  viaLoop_continuous h.forward h.canonical.toAnchor

lemma follow_loop {x} (a : Γ B) (p : EtPath (point B) x) :
    h.follow (a.trans p) = (h.loopMap a).trans (h.follow p) :=
  via_loop h.forward h.canonical.toAnchor a p

lemma follow_trans {x y} (p : EtPath (point B) x) (q : EtPath x y) :
    h.follow (p.trans q) = (h.follow p).trans (h.forward.sendPath q) :=
  via_trans h.forward h.canonical.toAnchor p q

omit [EtaleAnFacts] in
lemma baseEmbed_path :
    h.baseEmbed.path = (h.forward.sendPath (startC B)).trans (h.leg B.anchor).path := by
  rw [startC_path]
  unfold forward spMap
  rw [EtEmbedding.sendPath_path]
  exact EtEmbedding.comp_path ..

lemma follow_start :
    (h.follow (startC B)).trans (h.leg B.anchor).path = walk C h.head := by
  unfold follow viaPath
  erw [FPath.trans_assoc, ← h.baseEmbed_path]
  exact Return.undo (walk C h.head) h.baseEmbed.path

end Power

section
variable [EtaleAnFacts] {B : L.Base} {x y : B.plane}

lemma anPath_trans {z} (p : πpath x y) (q : πpath y z) :
    anPath B (p.trans q) = (anPath B p).trans (anPath B q) :=
  Arch.path_trans (planeMap B) p q

lemma walk_trans (p : πpath B.anchor x) (q : πpath x y) :
    walk B (p.trans q) = (walk B p).trans (anPath B q) := by
  rw [walk,anPath_trans, ← FPath.trans_assoc]
  rfl

lemma arch_walk (p : B.Loop) (q : πpath B.anchor x) :
    (arch B p).trans (walk B q) = walk B (p.trans q) := by
  rw [walk, ← FPath.trans_assoc, arch_startC, walk_trans]

end

namespace Power

variable {B C : L.Base} {e : ℕ} (h : Power B C e)
variable [EtaleAnFacts]

lemma follow_walk {x} (p : πpath B.anchor x) :
    (h.follow (walk B p)).trans (h.leg x).path = walk C (h.path p) := by
  rw [walk,h.follow_trans,FPath.trans_assoc,h.leg_square, ← FPath.trans_assoc,
    h.follow_start, ← walk_trans]
  rfl

lemma loopMap_arch (p : B.Loop) :
    h.loopMap (arch B p) = arch C (h.loop p) := by
  apply cancel_tail (walk C h.head)
  have e : (h.loop p).trans h.head = h.path p := by
    simp [loop, Path.Homotopic.Quotient.trans_assoc]
  rw [arch_walk,e,← h.follow_start,← FPath.trans_assoc, ← h.follow_loop,
    arch_startC,h.follow_walk]

omit [EtaleAnFacts] in
lemma bridge_square {x y : (EtSite (Sp B.line.R)).pt}
    {u v : (EtSite (Sp C.line.R)).pt}
    (i : EtEmbedding x y) (j : EtEmbedding u v)
    (p : EtEmbedding (h.forward x) u) (q : EtEmbedding (h.forward y) v)
    (e : q.hom.comp i.hom = j.hom.comp p.hom) :
    (h.forward.sendPath i.path).trans q.path = p.path.trans j.path := by
  have d : q.comp (i.push (Sp.map h.algebra)) = j.comp p := EtEmbedding.ext e
  unfold forward spMap
  rw [EtEmbedding.sendPath_path, ← EtEmbedding.comp_path, ← EtEmbedding.comp_path, d]

open Return

variable {K : IntermediateField ℚ ℂ} [NumberField K]

def link (r : Route B) (hx : r.z ∈ K) :
    EtEmbedding (h.forward (endpoint r.x (nf_le_qbar K hx)).geo)
      (endpoint (h.route r).x (nf_le_qbar K (h.route_mem r hx))).geo :=
  h.bridge (.id qbar) rfl

lemma follow_there (r : Route B) (hx : r.z ∈ K) :
    (h.follow (there r (nf_le_qbar K hx))).trans (h.link r hx).path =
      there (h.route r) (nf_le_qbar K (h.route_mem r hx)) := by
  apply cancel_tail (toComplex (h.route r).x
    (nf_le_qbar K (h.route_mem r hx))).embedding.path
  rw [there_walk,FPath.trans_assoc, ← h.bridge_square
    (toComplex r.x (nf_le_qbar K hx)).embedding
      (toComplex (h.route r).x (nf_le_qbar K (h.route_mem r hx))).embedding
      (h.link r hx) (h.leg r.x) rfl,
    ← FPath.trans_assoc, ← h.follow_trans, there_walk]
  exact h.follow_walk r.path

lemma loopMap_return (r : Route B) (hx : r.z ∈ K) (σ : GK K) :
    h.loopMap (Return.loop r hx σ) =
      Return.loop (h.route r) (h.route_mem r hx) σ := by
  apply cancel_tail (there (h.route r) (nf_le_qbar K (h.route_mem r hx)))
  rw [loop_there, ← h.follow_there r hx, ← FPath.trans_assoc, ← h.follow_loop,
    loop_there,h.follow_trans,FPath.trans_assoc,h.bridge_square (automorphism r.x hx σ).embedding
      (automorphism (h.route r).x (h.route_mem r hx) σ).embedding (h.link r hx) (h.link r hx) rfl,
    ← FPath.trans_assoc]

end Power

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
