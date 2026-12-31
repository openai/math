module

public import OAI.NumberTheory.Langlands.LatticeModifications.Trail
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedMotion

/-! # From the branch to the root -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k} {A B : CommAlgCat.{0} k} {a : ℕ} {t l m : ℕ∞}

section
variable {d : dataSpace p k σ w t l A}
    (r : MarkRange w a t l)
    (hd : (locus ..).mem d) (hb : (marked.piece p k σ w a).mem d.2.1)

lemma Witness.lifts {x b} (g : Witness d x b) : oak.Lifts d.1.clutch d.2.2 x b :=
  ⟨by rw [d.1.start]; exact g.clutch,g.key⟩

include r hd hb

omit r in
lemma key_near :
    Within a ((src ..).app d.1.clutch) ((tgt ..).app d.2.2) := by
  rw [d.1.start]; exact key_bound _ hd hb

lemma key_fits : oak.Fits σ a d.1.clutch d.2.2 where
  bound := key_near hd hb
  room := ⟨a,key_near hd hb,r.clutch⟩
  std := by
    refine ZariskiSep.eq_of_locEq ((locally_witness hd).mono ?_)
    rintro B φ ⟨x,b,h⟩
    rw [← Hom.naturality,latSpace.map_std]
    exact (congrArg (src ..).app h.key).trans (src_ofGauge ..)
  twist := by
    refine ZariskiSep.eq_of_locEq ((locally_witness hd).mono ?_)
    rintro B φ ⟨x,b,h⟩
    erw [← Hom.naturality,map_castAfter]
    exact (oak.twist_eq h.clutch h.key _).mpr h.mark

lemma path_target : d.2.1.val.tgt = (key_fits r hd hb).tip r.room := by
  refine ZariskiSep.eq_of_locEq ((locally_witness hd).mono ?_)
  rintro B φ ⟨x,b,h⟩
  rw [oak.Fits.tip_map]
  change (((dataSpace ..).map φ d).2.1.val.tgt) = _
  rw [h.endpoint, ((key_fits r hd hb).map φ).tip_eq r.room h.key,
    Hom.naturality, d.1.start]
  rfl

lemma can_trail :
    CanTransport ((key_fits r hd hb).trail r) d.1.path :=
  oak.Fits.can_trail _ _ (by rw [d.1.start, d.1.src]; rfl)

lemma path_eq :
    d.2.1.val = transport ((key_fits r hd hb).trail r) d.1.path (can_trail r hd hb) := by
  refine ZariskiSep.eq_of_locEq ((locally_witness hd).mono ?_)
  rintro B φ ⟨x,b,h⟩
  rw [map_transport]
  simp only [oak.Fits.map_trail]
  erw [oak.Fits.transport_trail ((key_fits r hd hb).map φ) r h.lifts]
  exact h.path

lemma witness {x b} (g : oak.Lifts d.1.clutch d.2.2 x b) : Witness d x b where
  clutch := by simpa only [d.1.start] using! g.clutch
  key := g.key
  mark := (key_fits r hd hb).lang g
  path := by rw [path_eq r hd hb]; exact oak.Fits.transport_trail _ _ g _ _
  endpoint := by
    rw [path_target r hd hb,oak.Fits.tip_eq _ _ g.key,d.1.start]; rfl

end

namespace piece
omit [Finite E]

variable (d : piece p k σ w a t l A)

abbrev data : dataSpace p k σ w t l A := d.val.1.val
lemma mem : (locus ..).mem (data d) := d.val.1.property
lemma result_eq : (data d).2.1 = d.val.2.val := d.property
lemma bound : (marked.piece p k σ w a).mem (data d).2.1 := by
  rw [result_eq]; exact d.val.2.property

end piece

variable (p k σ)

def root (r : MarkRange w a t l) :
    piece p k σ w a t l ⟶ oak p k n σ a t l :=
  oak.lift (project .. ≫ returnLeg.clutch ..) (tagKey ..)
    (fun _ d => key_fits r (piece.mem d) (piece.bound d))

@[reassoc (attr := simp)]
lemma root_clutch (r : MarkRange w a t l) :
    root p k σ r ≫ oak.clutch .. = project .. ≫ returnLeg.clutch .. := rfl

@[reassoc (attr := simp)]
lemma root_key (r : MarkRange w a t l) :
    root p k σ r ≫ oak.key .. = tagKey .. := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
