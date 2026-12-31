module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Blend

/-!
# Fiscal registers quote salable prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {S : Type*} {X : Wire g}

namespace Register

variable {p : Register U g S X} {r : ℝ} {a b : S → ℝ} {E F : Plate g X}

lemma Pays.anti (h : p.Pays a E) (hb : b ≤ a) : p.Pays b E :=
  Crate.Pays.anti h hb

lemma Pays.mono (h : p.Pays a E) (hle : ∀ᶠ i in U.f, F i ≤ E i) : p.Pays a F :=
  Crate.Pays.mono h (hle.mono fun _ hi => Mor.pull_mono _ hi)

-- Full and Cleared are defined via the crate; namespace helpers
-- keep the ordinary-wire payment statement here.

lemma Full.pay (h : p.Full a E) : p.Pays a E :=
  Crate.Full.pays h

lemma Full.clear {warm} (h : p.Full a E) : p.Cleared warm a E :=
  Crate.Full.cleared h

lemma Cleared.pay {warm} (h : p.Cleared warm a E) : p.Pays a E :=
  Crate.Cleared.pays h

lemma Full.congr (h : p.Full a E) (he : ∀ᶠ i in U.f, E i = F i) : p.Full a F :=
  ⟨h.pay.mono (he.mono fun _ hi => hi.ge), fun _ h' => (Crate.Full.spans h _ h').trans <|
    Crate.Below.of_eventually <| he.mono fun _ hi => Mor.pull_mono _ hi.le⟩

lemma pre_post (p : Register U g S X) (T : Plate g p.amb) :
    p.pre (p.post T) = T ⊔ p.ker :=
  funext fun _ => Mor.pull_push ..

lemma Fiscal.limit (h : p.Fiscal r) {t} {E F : Plate g X}
    (hlim : p.crate.Limit (fun i => gap (p.pre E i) (p.pre F i)) t) :
    p.money.pays (fun i => gap (E i) (F i)) t := by
  apply Tendsto.congr' ?_ hlim
  filter_upwards [h.epi] with i hi
  have eq : gap (p.pre E i) (p.pre F i) = gap (E i) (F i) :=
    (Mor.gap_gc ..).symm.trans <| congrArg (gap · (F i)) (hi.push_pull _)
  rw [eq]; rfl

lemma Fiscal.spans (h : p.Fiscal r) (he : p.Full a E) (hf : p.Pays a F) :
    p.money.pays (fun i => gap (F i) (E i)) 0 :=
  h.limit (Crate.Full.spans he _ hf)

lemma Fiscal.covers (h : p.Fiscal r) {warm}
    (he : p.Cleared warm a E) (room : p.crate.Room b)
    (hw : warm b) (hle : a ≤ b) (hf : p.Pays b F) :
    p.money.pays (fun i => gap (F i) (E i)) 0 :=
  h.limit (Crate.Cleared.covers he room hw hle _ hf)

lemma Fiscal.gap_limit (h : p.Fiscal r)
    (he : p.Full a E) (hf : p.Full b F)
    (ha : p.crate.Room a) (hb : p.crate.Room b) (hle : a ≤ b) :
    p.money.pays (fun i => gap (E i) (F i)) (p.crate.value b - p.crate.value a) :=
  h.limit (Crate.Full.gap he hf h.special.healthy ha hb hle)

lemma Fiscal.value (h : p.Fiscal r) (he : p.Full a E) (ha : p.crate.Room a) :
    p.money.pays (fun i => gap ⊤ (E i)) (p.crate.value a) := by
  apply h.limit (E := ⊤)
  rw [show p.pre ⊤ = ⊤ from funext fun i => Mor.pull_top _]
  exact Crate.Full.limit he h.special.healthy ha

lemma Fiscal.pays_post (h : p.Fiscal r) {T} (ha : p.crate.Room a)
    (hp : p.crate.Pays a T) : p.Pays a (p.post T) := by
  rw [Pays, pre_post]
  exact hp.sup (h.special.ker_pays ha)

lemma Fiscal.full_post (h : p.Fiscal r) {T} (ha : p.crate.Room a)
    (hf : p.crate.Full a T) : p.Full a (p.post T) :=
  ⟨h.pays_post ha hf.pays, fun _ h' => (hf.spans _ h').trans <| by
    rw [pre_post]
    exact Crate.Below.of_eventually <| Eventually.of_forall fun _ => le_sup_left⟩

lemma Fiscal.full_slice (h : p.Fiscal r) {t} (ht : p.crate.Deep t) :
    p.Full (fun _ => t) (p.slice t) := by
  have hpost : p.Full (fun _ => t) (p.post (p.crate.slice t)) := by
    rw [Full, pre_post, sup_comm]
    exact h.special.slice_full ht
  exact hpost.congr (h.epi.mono fun _ hi => Depths.push_D _ hi)

variable {L : Shelves g}

lemma Fiscal.sticker_of (h : p.Fiscal r)
    (ha : p.crate.Room a) {T}
    (hf : p.crate.Full a T)
    (ht : p.crate.Thick a T)
    (hs : ∀ᶠ i in U.f, (L i).sal (T i)) :
    ∃ E, p.Sticker L a E ∧ p.Full a E := by
  classical
  let P (i : I) :=
    ((g i).c.ev.map (p.send i)).Epic ∧ (L i).sal (T i)
  let E : Plate g X := fun i => if P i then p.post T i else ⊤
  refine ⟨E, ⟨?_, ?_⟩, (h.full_post ha hf).congr ?_⟩
  · intro i
    dsimp [E]
    split
    · rename_i hp
      exact (L i).map _ hp.2
    · exact (L i).top _
  · intro t hb i
    dsimp [E]
    split
    · rename_i hp
      exact (Depths.push_D _ hp.1).symm.le.trans <| Mor.push_mono _ (ht i t hb)
    · exact le_top
  · exact (h.epi.and hs).mono fun _ hp => (ite_eq_left hp).symm

/-- Printability via salable seed cuts. -/
lemma Fiscal.printable (h : p.Fiscal r)
    (seed : ∀ᶠ i in U.f, ∀ x, (L i).sal ((p.crate.stall i).seed x))
    (slice : ∀ᶠ i in U.f, ∀ t, (L i).sal ((p.crate.stall i).slice t)) :
    p.Printable L := by
  classical
  intro a ha
  obtain ⟨l,hf⟩ := h.special.healthy.exists_meet ha
  apply h.sticker_of ha hf (Crate.Sparse.thick _ _ _)
  filter_upwards [seed, slice] with i he hd
  change (L i).sal ((l i).inf _)
  induction l i using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact (L i).top _
  | insert _ _ _ ih =>
    rw [Finset.inf_insert]
    exact (L i).inf ((L i).sup (he _) (hd _)) ih

lemma Fiscal.exists_full (h : p.Fiscal r) (ha : p.crate.Room a) :
    ∃ E, p.Full a E := by
  obtain ⟨_,hf,_⟩ := h.special.healthy.exists_full ha
  exact ⟨_,h.full_post ha hf⟩


lemma Fiscal.rank_limit (h : p.Fiscal r) {t} (ht : 0 < t) (hd : p.crate.Deep t) :
    Tendsto (fun i => (g i).c.rank (X i) / (p.crate.stall i).unit) U.f (𝓝 r) := by
  have h' := h.value (h.full_slice hd) (Crate.deep_room hd)
  rw [h.special.value hd] at h'
  rw [← mul_div_cancel_left₀ r ht.ne']
  apply Tendsto.congr' ?_ (Tendsto.div_const h' t)
  filter_upwards [hd.2] with i hi
  let s := p.crate.stall i
  have he : gap ⊤ (p.slice t i) = s.width * t * (g i).c.rank (X i) := calc
    _ = len _ (p.slice t i).quot := by
      rw [gap, top_inf_eq, Sb.rk_top, Sb.rk_eq, sub_eq_iff_eq_add, add_comm, Length.sb_add_quot]
    _ = _ := by
      change (len _).h ((g i).g.ev (X i)) (s.width * t) = _
      rw [(g i).g.h, min_eq_left hi, max_eq_left (mul_pos s.width_pos ht).le]
  change gap _ _ / (s.width * s.unit) / t = _ / s.unit
  rw [he]
  field_simp [s.width_pos.ne']


lemma Fiscal.post_pre (h : p.Fiscal r) (E : Plate g X) :
    ∀ᶠ i in U.f, (g i).c.map (p.send i) (p.pre E i) = E i :=
  h.epi.mono fun _ hi => hi.push_pull _

section

variable {T : Type*} {V : Type*} {Y Z : Wire g}
    {q : Register U g T Y} {s : Register U g V Z}

lemma BlendAt.pays {f proto R} (h : p.BlendAt q s f proto R)
    {x y z} (hp : p.Fiscal x) (hq : q.Fiscal y) (hs : s.Fiscal z)
    {b : T → ℝ} {c : V → ℝ} {G}
    (ea : 0 ≤ a) (eb : 0 ≤ b) (room : s.crate.Room c)
    (tick : ∀ i j k, R i j k → c k ≤ a i + b j)
    (paid : p.Pays a E) (paid' : q.Pays b G) :
    s.Pays c (fun i => (g i).c.map (f i) ((g i).g.rect (E i) (G i))) := by
  apply (hs.pays_post room (h.blend.pays hp.special.healthy hq.special.healthy
    ea eb tick paid paid')).mono
  filter_upwards [h.square, hp.post_pre E, hq.post_pre G] with i he hi hj
  change _ ≤ (g i).c.map (s.send i) _
  rw [← (g i).c.map_seq, he, (g i).c.map_seq, (g i).g.map_rect, hi, hj]


end

lemma pre_wr (p : Register U g S X) (E : Plate g X) (B : Wire g) :
    (p.wr B).pre (E.wr B) = (p.pre E).wr B :=
  funext fun i => ((g i).c.comap_wr (f := p.send i) ..).symm

lemma ker_wr (p : Register U g S X) (B : Wire g) :
    (p.wr B).ker = p.ker.wr B := by
  have h₁ : (⊥ : Plate g X).wr B = ⊥ :=
    funext fun _ => Palet.wr_bot _
  have h₂ : p.pre ⊥ = p.ker :=
    funext fun _ => Mor.pull_bot _
  have h₃ : (p.wr B).pre ⊥ = (p.wr B).ker :=
    funext fun _ => Mor.pull_bot _
  rw [← h₂, ← pre_wr, h₁, h₃]

variable {B : Wire g}

lemma Pays.wr (he : p.Pays a E) (hb : Light U B) :
    (p.wr B).Pays a (E.wr B) := by
  rw [Pays, pre_wr]
  exact Crate.Pays.wr hb he

lemma Full.wr (he : p.Full a E) (hb : Light U B) (hf : p.crate.Healthy) (ha : p.crate.Room a) :
    (p.wr B).Full a (E.wr B) := by
  rw [Full, pre_wr]
  exact Crate.Full.wr hb he hf ha

lemma value_wr (hb : Light U B) (hf : p.crate.Healthy) (ha : p.crate.Room a) :
    (p.wr B).crate.value a = p.crate.value a :=
  hf.value_wr hb ha

lemma Fiscal.wr (h : p.Fiscal r) (hb : Light U B) :
    (p.wr B).Fiscal r where
  epi := by
    filter_upwards [h.epi] with i hi
    have htop : (g i).c.map (p.send i) ⊤ = ⊤ := (Mor.push_top _).trans hi.range
    rw [Mor.epic_iff_range, ← Mor.push_top]
    change (g i).c.map (p.send i ▷ₐ B i) ⊤ = ⊤
    rw [← Palet.wr_top, Palet.map_wr, htop, Palet.wr_top]
  special := {
    healthy := h.special.healthy.wr hb
    ker_pays := fun ha => by
      rw [ker_wr]
      exact (h.special.ker_pays ha).wr hb
    slice_full := by
      intro t hd
      have h₀ : (p.wr B).crate.slice t = (p.crate.slice t).wr B :=
        funext fun _ => (wr_D ..).symm
      have h₁ : (p.wr B).ker ⊔ (p.wr B).crate.slice t = (p.ker ⊔ p.crate.slice t).wr B := by
        rw [ker_wr, h₀]
        exact (show (p.ker ⊔ p.crate.slice t).wr B = p.ker.wr B ⊔ (p.crate.slice t).wr B
          from funext fun _ => Palet.wr_sup ..).symm
      rw [h₁]
      exact (h.special.slice_full hd).wr hb h.special.healthy (Crate.deep_room hd)
    value := fun hd => (value_wr hb h.special.healthy (Crate.deep_room hd)).trans
      (h.special.value hd)
  }

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
