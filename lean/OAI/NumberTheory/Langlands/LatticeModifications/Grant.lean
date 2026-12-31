module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Charter
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler

/-! # Grant the canonical licence to valid studios -/

@[expose] public section

noncomputable section


-- Control defeq costs for nested venue data
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Licence

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {U : Studio ι} {b} [CanvasLaw]

theorem Studio.Valid.canonical (v : U.Valid (Lab.orthant ι) b)
    (a : Axis d U.test) (cone : U.test.cone = Lab.orthant ι)
    {Y : Mint U.heart} (y : Y.Good 1) (m : Seal.Mode) :
    let A := U.stage (Lab.orthant ι)
    Canonical d U.test U.seed Y.metal (U.roll.post Y.up) m
      (A.sec m).C (A.sec m).P.price (A.gen m) := by
  intro A
  let L := Lab.orthant ι
  have r := v.priced y
  obtain ⟨Q, c, eq⟩ := tariff (h := r.feasible) v.rich a cone y.metal
  have sh := v.toCorrect.shadow y
  refine ⟨fun i => v.tail i, Q, c, U.shadow Y, sh,
    fun _ hb => (Test.clean v.rich.resolves).unique v.toCorrect.positive sh hb, ?_⟩
  let F := U.look Y L m
  let s : Seal (base U.test U.seed Y.metal Q (U.shadow Y)) :=
    { S := (A.seal m).S
      gen := (A.seal m).gen
      price := (A.seal m).price
      test := F.rep }
  have h := v.look m y
  refine ⟨s, ?_, ?_, Iso.refl _, ?_, ?_⟩

  · have u : (A.seal m).Spec m := v.ready.spec m
    have disp (z : L.tube) : ((A.seal m).price z).Display (Q z) F.h := by
      rw [← A.price_eq m z.2, eq z.2]
      exact DMap.shows_one.mp (h.shows z.2)
    obtain ⟨z,hz⟩ := Scene.tube_nonempty L
    refine ⟨?_, (disp ⟨_,hz⟩).reflectsIsomorphisms, fun z => disp z, u.complete, ?_, ?_⟩
    · change Nonempty (F.rep.comp ((A.seal m).gen) ≅ (U.shadow Y).diag)
      rw [sketch_iso, F.rep.sketch_comp, Graph.Rep.sketch_diag]
      exact h.gen
    · intro D E _ _ p G k e g
      exact u.lift ⟨e.conservative, ⟨e.echo.up, e.echo.down⟩, e.cuts, e.up, e.down⟩ g
    · intro D _ G H e e' o
      exact u.bijective (F := G) (G := H) ⟨e.up, e.down⟩ ⟨e'.up, e'.down⟩ o
  · intro i j
    constructor
    · change (A.sec m).C.NoNeg ((A.gen m).obj i) ((A.gen m).obj j)
      rw [DGCat.noNeg_shift]
      obtain ⟨z,_,t⟩ := v.tiny m Bool (fun | true => i | false => j)
        (show (0:ℝ) < 1/2 by norm_num)
      intro n hn
      let P := (A.sec m).P.price z
      have hn' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have l := P.low_mono ((P.low_shift_int n).mpr (t false).2)
        (show _ ≤ -(1/2) by linarith)
      have w := P.orth (t true).1 l
      exact ⟨fun a b => (w a).trans (w b).symm⟩
    · have k := Test.clean (M := Y.metal) v.rich.resolves
      obtain ⟨p⟩ := v.look_draws m y
      intro f g e
      exact (v.tiny m).faithful h.runs i j (k.faithful
        (k.lit v.toCorrect.positive (p.vertex i))
        (k.lit v.toCorrect.positive (p.vertex j)) _ _ e)
  · intro z
    rw [A.price_eq m z.2]
    exact (Price.Display.refl _).of_iso (DMap.hId _).symm
  · exact ⟨(A.gen m).postIso (DMap.hId _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {S : Test ι} {G : Graph}
variable {M : Metal} {R : Roll G S.Packet M.C.Obj} {m : Seal.Mode}
variable {C D : DGCat.{0}} [Stable C] [Stable D]
variable {p : (ι → ℂ) → Price C.triCat} {q : (ι → ℂ) → Price D.triCat}
variable {g : G.Rep C.Obj} {h : G.Rep D.Obj}

theorem Canonical.of_iso (k : Canonical d S G M R m D q h) (e : C ≅ D)
    (f : ∀ ⦃z⦄, z ∈ Probe.upper → (p z).Display (q z) e.hom.h)
    (u : Nonempty (g.post e.hom.h ≅ h)) : Canonical d S G M R m C p g := by
  obtain ⟨l,Q,c,a,r,w,s,t,cl,e',d,⟨v⟩⟩ := k
  refine ⟨l,Q,c,a,r,w,s,t,cl,e ≪≫ e',fun z => ?_,⟨?_⟩⟩
  · exact ((f z.2).trans (d z)).of_iso (e.hom.hComp _).symm
  · exact g.postIso (e.hom.hComp _) ≪≫ Graph.Rep.isoPost u.some e'.hom.h ≪≫ v

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
