module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oak
public import OAI.NumberTheory.Langlands.LatticeModifications.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Battery
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPerfect
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! Auxiliary lattices fixed under a clutch. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {a : ℕ}
  {X : Space k} {A : CommAlgCat.{0} k}
variable {t u l m : ℕ∞} {B : CommAlgCat.{0} k}


namespace isoJet

lemma shift_lower {c : isoJet p k n E m A} {M} (r : CanShift t c M)
    (i : u ≤ t) (h : l ≤ m) (r') :
    (lower i).app (shift t c M r) = shift u ((lower h).app c) M r' := by
  refine ZariskiSep.eq_of_locEq ((locally_gauge c).mono ?_)
  rintro B φ ⟨L,g,e⟩
  simp only [map_shift, ← Hom.naturality, ← e, lower_ofGauge, shift_ofGauge]

end isoJet
open isoJet

namespace sap

structure Stays (σ : Equiv.Perm E) (a : ℕ) (c : isoJet p k n E l A)
    (M : latSpace p k n E A) : Prop where
  near : Within a ((src ..).app c) M
  can : CanCarry c M
  lang : carry c M can = (latSpace.F p k n 1 σ).app M

variable {c : isoJet p k n E l A} {M : latSpace p k n E A}
lemma Stays.map (s : Stays σ a c M) (φ : A ⟶ B) :
    Stays σ a ((isoJet ..).map φ c) ((latSpace ..).map φ M) :=
  ⟨by rw [Hom.naturality]; exact s.near.map (latSpace.shrinkHom_map φ),
    s.can.map φ, by rw [← map_carry φ s.can,s.lang,Hom.naturality]⟩


lemma Stays.wired (s : Stays σ a c M) (r : CanShift t c M) :
    Wired σ (shift t c M r) := by rw [Wired,tgt_shift,s.lang,src_shift]

variable (p k n σ a l) in
def sub : Subsp (isoJet p k n E l ×ₛ latSpace p k n E) where
  mem x := Stays σ a x.1 x.2
  map φ _ h := h.map φ

end sap

variable (p k n σ a l) in
def sap := (sap.sub p k n σ a l).space

namespace sap

variable (p k n σ a l) in
def clutch : sap p k n σ a l ⟶ isoJet p k n E l := (sub ..).ι ≫ prod.fst
variable (p k n σ a l) in
def cell : sap p k n σ a l ⟶ latSpace p k n E := (sub ..).ι ≫ prod.snd

lemma stays (x : sap p k n σ a l A) :
    Stays σ a ((clutch ..).app x) ((cell ..).app x) := x.property

set_option backward.isDefEq.respectTransparency.types false in
variable (p k n σ) in
def wire (r : t + a + a ≤ l) : sap p k n σ a l ⟶ isoJet p k n E t where
  app x := shift _ _ _ ⟨a,(stays x).near,r⟩
  naturality φ x := by simp only [Hom.naturality,map_shift]

instance : ZariskiSep (sap p k n σ a l) := by
  delta sap
  exact ⟨fun h => Subtype.ext (ZariskiSep.eq_of_locEq
    (h.mono fun _ => congrArg Subtype.val))⟩

end sap

namespace oak

variable {c : isoJet p k n E l A} {j : isoJet p k n E t A} {M : latSpace p k n E A}


lemma Fits.fires (h : Fits σ a c j) :
    Fires σ (shift _ _ _ h.room) j :=
  ⟨⟨h.std, (src_shift _).symm⟩,h.twist⟩

lemma Fits.stays (h : Fits σ a c j) : sap.Stays σ a c ((tgt ..).app j) :=
  ⟨h.bound, h.room.canCarry, by
    have := h.fires.wired
    rwa [Wired,tgt_shift,src_shift] at this⟩

lemma of_fires (w : Within a ((src ..).app c) M) {r} (hj : Fires σ (shift t c M r) j) :
    Fits σ a c j ∧ (tgt ..).app j = M := by
  have e := hj.target.trans (src_shift _)
  subst M
  exact ⟨⟨hj.std,w,r,hj.twist⟩,rfl⟩

variable (p k n σ a t l) in
def ooze : oak p k n σ a t l ⟶ sap p k n σ a l :=
  (sap.sub ..).lift (prod.lift (clutch ..) (key .. ≫ tgt ..)) (fun x => (fits x).stays)

variable (p k n σ) in
lemma battery (r : t + a + a ≤ l) :
    Battery σ (ooze ..) (sap.wire p k n σ r) (key ..) where
  wired _ x := (sap.stays x).wired _
  fires _ x := (fits x).fires
  inj _ _ _ h e := Subtype.ext (Prod.ext (congrArg (sap.clutch ..).app h) e)
  surj _ x j h := by
    obtain ⟨hj,e⟩ := of_fires (sap.stays x).near h
    exact ⟨⟨(_,j),hj⟩,Subtype.ext (Prod.ext rfl e),rfl⟩


variable (p k n σ)
lemma zariski (r : t + a + a ≤ l) : Zariski (oak p k n σ a t l) := by
  refine zariski_saturated _ ?_
  rintro A ⟨c,j⟩ h
  change ZLocal A (fun φ => Fits σ a ((isoJet ..).map φ c) ((isoJet ..).map φ j)) at h
  have b : Within a ((src ..).app c) ((tgt ..).app j) := latSpace.within_local
    (h.mono fun _ g => by rw [← Hom.naturality,← Hom.naturality]; exact g.bound)
  refine ⟨ZariskiSep.eq_of_locEq (h.mono fun φ g => ?_), b, ⟨a,b,r⟩,
    ZariskiSep.eq_of_locEq (h.mono fun φ g => ?_)⟩
  · rw [← Hom.naturality,latSpace.map_std]; exact g.std
  · erw [← Hom.naturality,map_castAfter]; exact g.twist

lemma ooze_geo [LangAPI k] [TargetLocal (k := k) FiniteMap] {t : ℕ} (ht : 0 < (t : ℕ∞))
    (r : (t : ℕ∞) + a + a ≤ l) :
    FiniteMap (ooze p k n σ a t l) ∧ Etale (ooze p k n σ a t l) := by
  have := zariski p k n σ r
  exact (battery _ _ _ _ r).geo ht (relZariski _)


lemma ooze_surj [IntegralLang p n E] (ht : 0 < t) (r : t + a + a ≤ l) :
    Function.Surjective (ptMap (ooze p k n σ a t l)) := by
  intro x
  obtain ⟨K,_,_,_,_,_,x,rfl⟩ := pointAlgPerfect p x
  have : PerfectRing (CommAlgCat.of k K) p := inferInstanceAs (PerfectRing K p)
  have b := battery p k n σ r
  obtain ⟨j,hj⟩ := (b.wired x).solution ht
  obtain ⟨y,e,_⟩ := b.surj x j hj
  exact ⟨point y ⊥, by rw [ptMap_point,e]⟩

end oak
end OAI.NumberTheory.Langlands.LatticeModifications
