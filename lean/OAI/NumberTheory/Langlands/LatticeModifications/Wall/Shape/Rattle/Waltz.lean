module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Cutwater
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
import OAI.NumberTheory.Langlands.AG.Affine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Trough.Spigot
import OAI.NumberTheory.Langlands.AG.CartierDense

/-!
# Spooling the model and equipping it with an Airlock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Shape.Rattle.Fuel

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
  {o : r.Spark A} {f : Fuel o} (hf : f.Sound) {m : ℕ} {hm : 1 ≤ m}
  {B : R.Alg}

include hf

lemma Sound.val (z : r.Hot) (u : (f.M.spool hm).space B) (x : S.atlas ⊤ B)
    (e : (S.forget le_top).app x = ((f.M.spool hm).map.app u).2) :
    (f.coal z).u.ideal.val ((f.M.spoolMap hm).map.app u) =
      z.burr (l := ⊤) (by simp)
        (core.proj R.p _ (o.peg z ((f.M.spool hm).flexBase.app u))) ((S.page ⊤).app x) := by
  rw [hf.ideal]
  have w := congrArg (·.app u) (f.M.spool_square hm).w
  change (z.hub o).val ((_ ≫ f.M.map).app u) = _
  rw [w]
  let le : (1 : ℕ∞) ≤ m := by exact_mod_cast hm
  change Exchange.center _ _ _ (z.g _ ((S.page 1).app
    ((S.forget le).app (((f.M.spool hm).map.app u).2)))) = _
  rw [← e, z.page_lower, z.page_lower]
  rfl

lemma Sound.waltz [AmpleAPI] [ChartedAPI R.k] (solve : Exchange.LocalSolve)
    (room : Ballroom (f.M.spool hm)) : ∃ c : r.Airlock A (f.M.spool hm), c.Good o := by
  have h : 0 < (m : ℕ∞) := by exact_mod_cast hm
  let g : trough (f.M.spool hm) ⟶ f.M.space := prod.fst ≫ (f.M.spoolMap hm).map
  refine Trough.airlock (h := h) solve room hf.valid ?_
  intro z B x p
  let s := (f.coal z).u.stamp
  obtain ⟨a,_,hn⟩ := s.principal.near_span s.fg (g.app x) p
  refine hn.mono ?_
  intro C k e
  rw [← g.naturality] at e
  have eq := hf.val z _ _ (Trough.left _ h ((trough _).map k x))
  exact ⟨_,eq.symm.trans e⟩

end Shape.Rattle.Fuel

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {T : Trait S} {m : ℕ}

lemma mist_affine (S : Shape R) : IsAffine S.inputs := by
  have h := S.inputsOrd_affine
  have := h.isIso_corePerfection R.p
  exact (Affine.of_isIso (S.inputsOrd.corePerfection R.p)).isAffine (h.perfection R.p)

variable [ChartedAPI R.k]

lemma mist_pqp [AmpleAPI] (S : Shape R) [LandAPI S] : PerfectQP S.inputs := by
  let e : S.inputs ≅ pt R.k ×ₛ S.inputs :=
    { hom := prod.lift (toPt _) (𝟙 _)
      inv := prod.snd
      hom_inv_id := rfl
      inv_hom_id := prod.hom_ext (Subsingleton.elim ..) rfl }
  exact (Charted.of_iso e (LandAPI.wind (PerfectQP.pt R.p).charted).1).perfectQP
    ((mist_affine S).ample (.one _))

variable [Brooke.Bay R]

lemma ballroom [AmpleAPI] [LandAPI S] {M : Model (Layer.plain S m) T}
    (h : M.Valid) : Ballroom M := by
  have hp := h.proper.rep (IsPullback.id_horiz _) (Layer.plain_pqp ..)
  have := hp.qcSepScheme
  exact {
    valid := h
    sep := QcSepScheme.separated
    airy := (LandAPI.fresh M.act).toAiry
    total := hp.prod (mist_pqp S)
    stream := (LandAPI.wind h.charted).2.1
    pipe := ((mist_affine S).affine .pt _).base (prod.isPullback ..).flip
  }

lemma fans_forget (S : Shape R) {n} (h : n ≤ m) :
    Fans ((Layer.plain S m).forgetPlain h).map := fun _ _ _ _ _ sq =>
  (((Layer.plain S m).forgetPlain h).broad (Layer.water_valid ..)
    (Layer.water_valid ..) rfl).open_base sq.flip

lemma fans_spool (M : Model (Layer.plain S 1) T) (h : 1 ≤ m) :
    Fans (M.spoolMap h).map :=
  (fans_forget S h).base (M.spool_square h).flip

variable {A : Ordnance S} {r : S.Rattle} {o : r.Spark A} {f : Fuel o}

namespace Fuel.Sound

lemma spool_polarized (hf : f.Sound) (h : 1 ≤ m) : (f.M.spool h).Polarized :=
  hf.polarized.reindex _ _ (Layer.water_valid ..) (fans_spool _ _).op

omit [ChartedAPI R.k] [Brooke.Bay R] in
lemma spool_loose (hf : f.Sound) (h : 1 ≤ m) : (f.M.spool h).Loose A.N :=
  hf.loose.reindex _ _

variable [LandAPI S] [AmpleAPI]

lemma room (hf : f.Sound) (h : 1 ≤ m) : Ballroom (f.M.spool h) :=
  ballroom (hf.spool_polarized h).toValid

lemma airlock (hf : f.Sound) (solve : Exchange.LocalSolve) (h : 1 ≤ m) :
    ∃ c : r.Airlock A (f.M.spool h), c.Good o :=
  hf.waltz solve (hf.room h)

end Fuel.Sound

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
