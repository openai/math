module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Dividend
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault
import OAI.NumberTheory.Langlands.LatticeModifications.Census.Shines.SeatPlate
import OAI.NumberTheory.Langlands.LatticeModifications.Dividend.Tariff

/-!
# Pricing unmodified unary deployments at a radiant census
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall Campaign

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {c : Census}
  [GenericKit.{0}] [Serre.Available.{0}] [WarrantLaw.{0,0}]
  {K : LabelKit} {R : RateAtlas K} {H : Fleet R p}
  {fit : l.Quake → Prop}

lemma Census.Radiant.dividend (rad : c.Radiant) (vital : H.Vital.{0} l)
    (shelf : H.ShelfLaw l fit) :
    H.Dividend fit (c.emblem l) := by
  intro y I C _ _ _ _ _ _ _ _ _ U _ D r A rv fits member v hv hc j sj
  have sh := shelf r D (v := v) member rv fits (r.live_top U A)
    (fun i => congr_fun hv i) hc
  have hot := (vital _ _ member v ⊤ rv hc).1 (by rw [hv]; exact tendsto_const_nhds)
  apply Dividend.unary sj
  intro L ho
  obtain ⟨I,_,_,g,D,k,G,w,hk,⟨b,rfl⟩,fits⟩ := ho.ok
  apply Dividend.tariff (v := v) rv sh (k.estate_sound w) k.paid
    (G.mix w) b.site ho.honest
  refine .of_forall ?_
  rintro ⟨X,hx⟩
  refine ⟨_,G.watcher _,G.views,k.lamp X (G.tags r.v0),rfl,rfl,?_,?_⟩
  · intro a
    filter_upwards [rad.raw_eq hk X hx G G.views fits rv.v a] with j h x
    refine Eq.trans ?_ (h x).symm
    exact congrArg (k.fee X hx a) (b.eq_loc subset_rfl x)
  · change Statute.Warrant _ _ _ _ _ _ _ (k.price X hx (g.split (w (G.mix w _))))
    rw [G.mix_apply]
    obtain ⟨f,pass,matched⟩ := rad.lens hk X hx G r.v0 r.s0 r.x ⊤ A fits
      (fun i => rv.legal _ (G.views.mem i))
    exact ⟨rad.proper hk fits X,f,pass,hot.vital (G.sees _) matched⟩

end OAI.NumberTheory.Langlands.LatticeModifications
