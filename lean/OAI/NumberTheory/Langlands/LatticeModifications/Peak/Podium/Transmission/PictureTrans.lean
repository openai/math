module

public import OAI.NumberTheory.Langlands.Price.PeakAPI
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.BUP.Map
public import OAI.NumberTheory.Langlands.Fare
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.Moves
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase
import OAI.NumberTheory.Langlands.FareUtil
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.DG.Exact

/-!
BUP enhanced transmission furnished with bulk preservation.
Makes a zoom evaluator; fare limits on representatives.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open DG CategoryTheory _root_.Filter Topology

variable {I : Type} {U : UFrame I} {C : DGCat.{0}} [Stable C]
  {D : I → DGCat.{0}} [∀ i, Stable (D i)]

structure Transmission (K : BUP U (fun _ => C)) (L : BUP U D)
    (f : ∀ i, Enh C (D i)) (F : Enh K.cat L.cat) : Prop where
  via : K.Via L id (fun i => DMap.mk (f i)) (DMap.mk F)
  bulk (x : K.pre.Obj) : L.Bulk (fun i => (f i).ob (x.1 i))

namespace Transmission

open Langlands

variable {K : BUP U (fun _ => C)} {L : BUP U D}
    {f : ∀ i, Enh C (D i)} {F : Enh K.cat L.cat}

lemma object (h : Transmission K L f F) (x : K.pre.Obj) :
    Nonempty (L.ob ⟨_, h.bulk x⟩ ≅ F.ob (K.ob x)) := by
  obtain ⟨e⟩ := h.via.obj x ⟨_, h.bulk x⟩ (fun i => ⟨DMap.objMk (f i) _⟩)
  exact ⟨e.symm ≪≫ DMap.objMk F _⟩

variable [BUP.Law] [U.CI] {P : I → Price C.triCat} {Q : ∀ i, Price (D i).triCat}

lemma transmit (m : K.MatchesNow P) (n : L.MatchesNow Q) {d k : ℝ}
    (hs : ∀ᶠ i in U.f, (P i).Sends (Q i) (f i).h d ∧
      ∀ X, (Q i).mass ((f i).ob X) ≤ k * (P i).mass X) :
    ∃ F, Transmission K L f F := by
  have moves : (BUP.series U P).Moves (BUP.series U Q) (fun i => (f i).h) d k :=
    hs.mono fun i b => Price.moves_delay (f i).exact b.1 b.2
  have bulk (x : K.pre.Obj) : L.Bulk (fun i => (f i).ob (x.1 i)) :=
    n.bulk.mpr (moves.bulk (m.bulk.mp x.2))
  have neg (x : K.pre.Obj) (e : K.kernel x) : L.Neg (fun i => (f i).ob (x.1 i)) :=
    (n.neg (bulk x)).mpr (moves.neg ((m.neg x.2).mp e))
  refine ⟨(K.send L id (fun i => DMap.mk (f i))).rep, ?_, bulk⟩
  rw [DMap.mk_rep]
  have v := m.valid.flow_enh n.valid (fun i => (f i).comp (K.eval i).enh) bulk neg
  simp only [DMap.mk_comp] at v
  exact v

lemma limit (h : Transmission K L f F) (n : L.MatchesNow Q)
    {x : K.pre.Obj} {y : L.cat.Obj} (i : F.ob (K.ob x) ≅ y) :
    Tendsto (fun t => (Q t).fare ((f t).ob (x.1 t))) U.f
      (𝓝 ((L.nowPrice Q n.priced).fare y)) := by
  let z : L.pre.Obj := ⟨_, h.bulk x⟩
  let e : y ≅ L.ob z := ((h.object x).some ≪≫ i).symm
  apply Lab.Fare.tendsto_mk
  · rw [Price.fare_m, Price.mass_iso _ e]
    exact n.tendsto_mass z
  · rw [Price.fare_Z, Price.Z_iso _ e]
    exact n.tendsto_Z z
  · intro p
    rw [Price.fare_r, Price.r_iso _ p e]
    exact n.tendsto_r p z

lemma evaluator (h : Transmission K L f F) (n : L.MatchesNow Q)
    {R : DGCat.{0}} [Stable R] (G : Enh R K.cat) :
    Price.Zoom.Evaluator (E := R.triCat) G.h Q (fun i => (f i).h)
      (L.nowPrice Q n.priced) (F.comp G).h where
  exact := (F.comp G).exact
  charge _ _ i := (h.limit n (F.h.mapIso i)).fare_Z
  mass _ _ i := (h.limit n (F.h.mapIso i)).fare_m
  r p _ _ i := (h.limit n (F.h.mapIso i)).fare_r p

end Transmission
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
