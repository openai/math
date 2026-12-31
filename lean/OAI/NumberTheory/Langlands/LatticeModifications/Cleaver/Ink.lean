module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Positive
import OAI.NumberTheory.Langlands.DG.Whisk

/-! # Reading ink along a positive pad -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Cache Rees _root_.CategoryTheory DG Probe

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
variable {K ι σ : Type} [Finite σ] {T : Test ι} {d : σ → ℕ} {s : Lab.Stencil σ ι}
variable {X Y : DGCat.{0}}


section

-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

variable (d₀ : S → Line ℚ d → Prop) (P : T.Pencil d s)

abbrev ink (n : Nick K (cpx S) (T.Rep X)) :=
  n.map (atGens _ ⋙ Pad.render d₀ (T.observe X ⋙ (Functor.whiskeringLeft ..).obj P.f))

theorem ink_app (n : Nick K (cpx S) (T.Rep X)) (a) :
    (ink d₀ P n).app a =
      (n.post (T.atPacket _ (P.f.obj a.x)).enh).eval ((cpx.ι _).obj a.s) := by
  apply congrArg (Row.mk (ink d₀ P n |>.app a).src (ink d₀ P n |>.app a).tgt)
  funext k
  let q := T.atPacket X (P.f.obj a.x)
  change q.h.map (atV (n.cash k) ((cpx.ι S).obj a.s)) =
    atV (postMap q.enh (n.cash k)) ((cpx.ι S).obj a.s)
  rw [atV_postMap, Strict.enh_h_map]

theorem ink_move (n : Nick K (cpx S) (T.Rep X)) {a b} (u : a ⟶ b) :
    (ink d₀ P n).src.map u =
      ((n.post (T.atPacket _ (P.f.obj a.x)).enh).src.h).map ((cpx.ι _).map u.s) ≫
        (n.src.ob ((cpx.ι _).obj b.s)).h.map (T.gen.map (P.f.map u.x)) := by
  let q := T.atPacket X (P.f.obj a.x)
  let m := (cpx.ι _).map u.s
  change _ = (q.enh.comp n.src).h.map m ≫ _
  rw [DGCat.Obj.comp_h_map, Strict.enh_h_map]
  rfl

end

variable {C : Type} [SmallCategory C]

abbrev soak (g : Enh X Y) (r : Row K (C ⥤ X.Obj)) :=
  r.map ((Functor.whiskeringRight ..).obj g.h)

abbrev scriptRow (n : Nick K (cpx S) X) := n.map (atGens X)


def txtPost (g : Enh X Y) (n : Enh (cpx S) X) :
    (atGens _).obj (g.comp n) ≅ (atGens _).obj n ⋙ g.h :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun u =>
    (Category.comp_id _).trans ((DGCat.Obj.comp_h_map g n ((cpx.ι _).map u)).trans
      (Category.id_comp _).symm)

def emboss (g : Enh X Y) (n : Nick K (cpx S) X) :
    scriptRow (n.post g) ≅ soak g (scriptRow n) := by
  refine Row.isoMk (txtPost g n.src) (txtPost g n.tgt) ?_
  intro k
  refine NatTrans.ext (funext fun a => ?_)
  change atV (postMap g (n.cash k)) ((cpx.ι _).obj a) ≫ 𝟙 _ =
    𝟙 _ ≫ g.h.map (atV (n.cash k) _)
  rw [atV_postMap, Category.id_comp, Category.comp_id]

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
