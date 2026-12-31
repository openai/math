module

public import OAI.NumberTheory.Langlands.Probe.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.LampSquare
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Restricting a single witness of `Valid.look_draws` to frames along pencils -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe

variable {σ : Type} {d : σ → ℕ}

namespace Light

variable {D : DGCat.{0}} {G : Graph} {M N : Metal} {K : Light D M d}
    {R : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep D.Obj}

def Frame.fpre (x : Frame K R g) {H : Graph} (f : Graph.Map H G) :
    Frame K (R.pre f) (g.pre f) := x.pre f

def Frame.usingMatch (x : Frame K R g) {S} (a : R.Match S) : Frame K S g :=
  x.restrict a

theorem Frame.fpre_iso (x : Frame K R g) {H : Graph} (f : Graph.Map H G) (i t u) :
    (x.fpre f).iso i t u = x.iso (f.obj i) t u := rfl

theorem Frame.usingMatch_iso (x : Frame K R g) {S} (a : R.Match S) (i t u) :
    (x.usingMatch a).iso i t u = x.iso i t (a.live u) ≪≫ a.iso i t u := rfl

variable (K) (F : M.C ⟶ N.C)

open CategoryTheory.Functor

-- Definitional composites
set_option backward.isDefEq.lazyProjDelta false

def viaPost :
    (post K F).h ⋙ (N.portrait d).view ≅
      K.h ⋙ (M.portrait d).view ⋙ (whiskeringRight ..).obj F.h :=
  isoWhiskerRight (K.hComp (F.diag _)) _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (postPanel d F)

def tracePost (t) : trace (post K F) t ≅ trace K t ⋙ F.h :=
  isoWhiskerRight (viaPost K F) ((evaluation ..).obj t)

variable {K}

def Frame.fpost (x : Frame K R g) (F : M.C ⟶ N.C) :
    Frame (Light.post K F) (R.post F.h) g :=
  (x.post F.h).ofIso (g.postIso (viaPost K F))

theorem Frame.fpost_iso (x : Frame K R g) (i t u) :
    (x.fpost F).iso i t u = (tracePost K F t).app _ ≪≫ F.h.mapIso (x.iso i t u) := rfl

end Light

namespace Studio

variable {ι : Type} (U : Studio ι) (L : Lab ι) (m : Seal.Mode) (Y : Mint U.heart)

abbrev sight :=
  (U.look Y L m).h ⋙ U.test.observe Y.metal.C

abbrev seen (p : U.test.Packet) :=
  U.sight L m Y ⋙ (evaluation ..).obj p

/-- Witness of look_draws (one family on the entire live domain). -/
abbrev Sightline :=
  (U.roll.post Y.up).Frame (((U.stage L).gen m).post (U.sight L m Y))

def Sightline.iso {U L m Y} (x : Sightline (ι := ι) U L m Y) (i p)
    (u : U.roll.live i p) :
    (U.seen L m Y p).obj (((U.stage L).gen m).obj i) ≅ Y.up.obj (U.roll.obj i p) :=
  (x.vertex i).iso p u

open CategoryTheory.Functor
variable [Fintype σ] [RoofLaw] {s : Lab.Stencil σ ι} (P : U.test.Pencil d s)

def lampSight :
    (U.lamp L m Y P).h ⋙ (Y.metal.portrait d).view ≅
      U.sight L m Y ⋙ (whiskeringLeft ..).obj P.f :=
  isoWhiskerRight ((U.look Y L m).hComp (P.light Y.metal)) _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (P.light_iso Y.metal) ≪≫
      (associator _ _ _).symm

def lampTrace (t : Line ℚ d) :
    Light.trace (U.lamp L m Y P) t ≅ U.seen L m Y (P.f.obj t) :=
  isoWhiskerRight (U.lampSight L m Y P) ((evaluation ..).obj t)

variable {U L m Y}

-- Definitional composites
set_option backward.isDefEq.lazyProjDelta false

def Sightline.frame (x : Sightline U L m Y) (P : U.test.Pencil d s) :
    Light.Frame (U.lamp L m Y P) ((U.film P).post Y.up) ((U.stage L).gen m) :=
  (x.via P.f).ofIso (((U.stage L).gen m).postIso (U.lampSight L m Y P))

theorem Sightline.frame_iso (x : Sightline U L m Y) (i t u) :
    (x.frame P).iso i t u =
      (U.lampTrace L m Y P t).app _ ≪≫ x.iso i (P.f.obj t) u := rfl

omit [RoofLaw] in
theorem Valid.sightline [CanvasLaw] {b} (v : U.Valid L b)
    (m : Seal.Mode) {r} (y : Y.Good r) : Nonempty (U.Sightline L m Y) :=
  v.look_draws m y

end Studio

end OAI.NumberTheory.Langlands.LatticeModifications
