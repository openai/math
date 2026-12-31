module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Recital.Volumes
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Mic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Tests

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

open Clip

namespace Radio
variable (ρ : Radio c M u k)
    {Y : Space R.k} {G : GD Y} {j : Y ⟶ M.special.space}
    (J : G.Map M.special.gd j)
    [ChartedAPI R.k] [FpqcSheaf (pit c)]

lemma showtime (le : (1 : ℕ∞) ≤ O.level)
    (cy : Charted Y) (ca : Charted G.arr)
    (van : ∀ {A : R.Alg} [PerfectRing A R.p] (x : Y A),
      u.ideal.val ((j ≫ M.spIncl).app x) = ⊥) :
    ∃ (f : Y ⟶ pit c) (F : G.Map (GD.discrete _) f),
      ρ.through.Shows (j ≫ M.spIncl) f ∧
      ∀ i, EPicR.pull F (EPicR.cls (rest (c.profile.castLine c.a R.k i))) =
        EPicR.pull (J.trans (M.special.lowMap le)) (S.widthPart ⟨c.i,i⟩) := by
  have q {A : R.Alg} [PerfectRing A R.p] (x : Y A) :
      Airwave c M u ((j ≫ M.spIncl).app x) :=
    Probe.residue (M.param_sp _) (van x)
  obtain ⟨f,hf⟩ := mic R.p (Y := pit c) cy (fun x => ρ.through.point (q x)) (by
    intro A B _ _ φ x
    symm
    apply ρ.through.naturality φ (restrictMap _ φ)
    · exact (j ≫ M.spIncl).naturality φ x |>.symm
    · rw [map_zero]
    · intro; rfl)
  have eq : G.src ≫ f = G.tgt ≫ f := by
    apply (Net.crystal_thick R.p ca).covers.hom_ext
    intro A a hp
    have : PerfectRing A R.p := hp
    rw [comp_app,comp_app,hf,hf]
    exact ρ.through.inv ((GD.Edge.mk (G := G) (a := a) rfl rfl).push (J.trans M.gdSp)) _ _
  let F : G.Map (GD.discrete _) f :=
    ⟨G.src ≫ f, fun _ => rfl, fun a => congrArg (fun t => t.app a) eq, fun _ _ _ =>
      congrArg f.app (G.src_comp ..)⟩
  refine ⟨f,F,fun A x p => ?_,?_⟩
  · have := p.perfect
    exact (hf x).symm
  suffices Nonempty (Recital c (J.trans (M.special.lowMap le)) F) from
    this.some.volume cy ca
  have low {A} (x : Y A) : (j ≫ M.special.low le).app x =
      (M.map ≫ O.base ≫ S.forget le).app ((j ≫ M.spIncl).app x) :=
    congrArg (O.base ≫ S.forget le).app (j.app x).prop.symm
  have actor {A} (a : G.arr A) : ((J.trans (M.special.lowMap le)).arr.app a).actor =
      Actor.lower le ((J.trans M.gdSp).arr.app a).actor :=
    congrArg (Actor.lower le) (Actor.lower_refl (J.arr.app a).actor).symm
  exact ⟨fun x => ρ.riff (q x),
    fun x => hf x ▸ ρ.riff_decode (q x),
    fun φ x => ρ.riff_nat φ (((j ≫ M.spIncl).naturality φ x).symm) _ _,
    fun h => ρ.riff_solo (h.push (J.trans M.gdSp)) _ _ le _
      ((h.push (J.trans (M.special.lowMap le))).src.trans (low _))
      ((h.push (J.trans (M.special.lowMap le))).tgt.trans (low _)) (actor _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio
