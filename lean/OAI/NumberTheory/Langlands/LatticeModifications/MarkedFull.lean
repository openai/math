module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedWitness
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.LatticeModifications.FrobGauge
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! # Full precision markers -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}
variable {A B : CommAlgCat.{0} k} [Finite E]

namespace isoJet

variable (p k n E) in
/-- Read a full jet. -/
def fullGauge : isoJet p k n E ⊤ ⟶ ghostGauge p k n E :=
  inv (fromGauge ..) ≫ prod.snd

lemma fullGauge_ofGauge (L : latSpace p k n E A) (g : ghostGauge p k n E A) :
    (fullGauge ..).app (ofGauge ⊤ L g) = g :=
  congrArg Prod.snd (congrArg (·.app (L,g)) (IsIso.hom_inv_id (fromGauge p k n E ⊤)))

lemma ofGauge_fullGauge (j : isoJet p k n E ⊤ A) :
    ofGauge ⊤ ((src ..).app j) ((fullGauge ..).app j) = j := by
  obtain ⟨⟨L,g⟩,rfl⟩ := ((Space.isIso_iff_bijective (fromGauge p k n E ⊤)).mp inferInstance A).surjective j
  erw [fromGauge_app, src_ofGauge, fullGauge_ofGauge]

end isoJet

namespace uBranch

section
variable {t l : ℕ∞} {d : dataSpace p k σ w t l A} {x b : ghostGauge p k n E A}

lemma Witness.local
    (h : ZLocal A fun φ => Witness ((dataSpace ..).map φ d)
      ((ghostGauge ..).map φ x) ((ghostGauge ..).map φ b)) :
    Witness d x b where
  clutch := ZariskiSep.eq_of_locEq (h.mono (fun φ h => by rw [isoJet.map_ofGauge]; exact h.clutch))
  key := ZariskiSep.eq_of_locEq (h.mono (fun φ h => by
    rw [isoJet.map_ofGauge, Gr.base_inv, latSpace.map_std]; exact h.key))
  mark := ZariskiSep.eq_of_locEq (h.mono (fun φ h => by
    rw [isoJet.map_ofGauge, Gr.base_inv, latSpace.map_std, Gr.base_mul, fx, ← Hom.naturality]
    exact h.mark))
  path := ZariskiSep.eq_of_locEq (h.mono (fun φ h => by
    rw [Gr.Ac.natural, fx, ← Hom.naturality]; exact h.path))
  endpoint := ZariskiSep.eq_of_locEq (h.mono (fun φ h => by
    rw [Gr.Ac.natural, ← chain.map_tgt]; exact h.endpoint))

end

variable {d : dataSpace p k σ w ⊤ ⊤ A} {x b : ghostGauge p k n E A}

lemma Witness.full_key (h : Witness d x b) :
    ((isoJet.fullGauge ..).app d.2.2)⁻¹ = x := by
  rw [h.key, isoJet.fullGauge_ofGauge, inv_inv]

lemma Witness.full_clutch (h : Witness d x b) :
    (isoJet.fullGauge ..).app d.1.clutch = b := by
  rw [h.clutch, isoJet.fullGauge_ofGauge]

lemma Witness.exact_mark (h : Witness d x b) :
    x = fx σ x * b := by
  conv => lhs; rw [← h.full_key]
  rw [h.mark, isoJet.fullGauge_ofGauge, inv_inv]

lemma witness_full (hd : (locus ..).mem d) :
    Witness d ((isoJet.fullGauge ..).app d.2.2)⁻¹ ((isoJet.fullGauge ..).app d.1.clutch) := by
  refine Witness.local ((locally_witness hd).mono ?_)
  rintro B φ ⟨x',b',h⟩
  rw [Gr.base_inv, ← Hom.naturality, ← Hom.naturality]
  convert h using 1
  · exact h.full_key
  · exact h.full_clutch

variable (p k σ w) in
def fullMarker : uBranch p k σ w ⊤ ⊤ ⟶ ghostGauge p k n E where
  app d := ((isoJet.fullGauge ..).app ((key ..).app d))⁻¹
  naturality _ _ := by rw [Hom.naturality, Hom.naturality, Gr.base_inv]

lemma full_witness (d : uBranch p k σ w ⊤ ⊤ A) :
    Witness d.1 ((fullMarker ..).app d) ((isoJet.fullGauge ..).app ((atlas ..).app d).clutch) :=
  witness_full d.property


lemma full_ext {d d' : uBranch p k σ w ⊤ ⊤ A}
    (ha : (atlas ..).app d = (atlas ..).app d')
    (hx : (fullMarker ..).app d = (fullMarker ..).app d') :
    d = d' := by
  refine Subtype.ext (Prod.ext ha (Prod.ext (Subtype.ext ?_) ?_))
  · change d.1.1 = d'.1.1 at ha
    rw [(full_witness d).path, (full_witness d').path, ha, hx]
  · rw [(full_witness d).key, (full_witness d').key, hx]

lemma full_range [PerfectRing A p] (u : uAtlas p k σ w ⊤ A)
    (x : ghostGauge p k n E A) :
    (∃ d, (atlas p k σ w ⊤ ⊤).app d = u ∧ (fullMarker ..).app d = x) ↔
      x = fx σ x * (isoJet.fullGauge ..).app u.clutch ∧
      Commens ((latSpace.ghostAc ..).act x u.base) (latSpace.std p n E A) := by
  constructor
  · rintro ⟨d,rfl,rfl⟩
    have h := full_witness d
    refine ⟨h.exact_mark,?_⟩
    have e : ((result ..).app d).val.tgt =
        (latSpace.ghostAc ..).act _ ((atlas ..).app d).base :=
      h.endpoint
    rw [← e]; exact (marked.isMarked _).finite
  · rintro ⟨hx,c⟩
    have e := isoJet.ofGauge_fullGauge u.clutch
    rw [u.start] at e
    let path := (chain.ghostAc ..).act (fx σ x) u.path
    have tgt : path.tgt = (latSpace.ghostAc ..).act x u.base := by
      rw [chain.ghost_tgt, ← u.finish]
      conv => rhs; rw [hx]
      nth_rw 1 [← e]
      rw [Gr.Ac.mul_act, isoJet.tgt_ofGauge]

      rfl
    have m : IsMarked σ path :=
      ⟨by rw [tgt, chain.ghost_src, latSpace.F_gauge, u.src], by rwa [tgt]⟩
    let d : dataSpace p k σ w ⊤ ⊤ A :=
      (u, ⟨path,m⟩, isoJet.ofGauge ⊤ (latSpace.std p n E A) x⁻¹)
    have h : Witness d x ((isoJet.fullGauge ..).app u.clutch) :=
      ⟨e.symm, rfl, by rw [← hx], rfl, tgt⟩
    exact ⟨⟨d,h.mem_perfect⟩,rfl,h.full_key⟩

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
