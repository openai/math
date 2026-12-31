module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Digit
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.BandBasic

/-! Building horizontal quotient rows and verifying generic laws by calibration. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick
open scoped Ac

variable {K P : GField} {r : Request K P} {s : Press r} {D : ℝ} {Ω : Type}
  {A : Source s Ω D}

namespace Chart

structure Routes (C : Chart A) : Prop where
  epic {ν} (hν : FitsCut D ν) : (A.ar.gen.map (C.send ν)).Epic
  ker {ν} (hν : FitsCut D ν) : (A.ar.gen.map (C.send ν)).ker = pack A.tooth ν
  digit {ν} (hν : FitsCut D ν) (q w) :
    C.digit ν q w = (A.ar.gen.map (C.send ν)).push (A.tooth q (w + ν q))
  trans {ν μ} (hν : FitsCut D ν) (hμ : FitsCut D μ) (he : ν ≤ μ) :
    C.send ν ≫ₐ C.proj ν μ = C.send μ

variable [PitchAPI] {l : Panel.Law Ω} (h : A.Good l)
include h

theorem exists_routes : ∃ C : Chart A, C.Routes := by
  choose row send he hk fac using fun ν =>
    h.quotients A.X _ (h.d_teeth ν)
  classical
  have hp (ν μ : Digits) :
      ∃ p, ν ≤ μ → send ν ≫ₐ p = send μ := by
    by_cases e : ν ≤ μ
    · obtain ⟨p,hp⟩ := fac ν (send μ) (by rw [hk]; exact h.root_meter.pack_mono e)
      exact ⟨_, fun _ => hp⟩
    · exact ⟨0, fun w => (e w).elim⟩
  choose proj hproj using hp
  exact ⟨⟨row,send,proj,fun ν q w => (A.ar.gen.map (send ν)).push (A.tooth q (w+ν q))⟩,
    fun _ => he _, fun _ => hk _, fun _ _ _ => rfl, fun _ _ => hproj _ _⟩

end Chart

namespace Chart.Routes

variable {C : Chart A} (c : C.Routes)
variable [PitchAPI] {l : Panel.Law Ω} (h : A.Good l)
variable {ν μ : Digits} (hn : FitsCut D ν)

include c h hn

lemma tag :
    A.comp.Tag (s.R.gen.map (s.desk.proj K r.anchor D (rest D ν) ν)).ker
      (A.ar.gen.map (C.send ν)).ker := by
  rw [c.ker hn,(h.law.desk.digits ..).proj_ker hn.cut (rest_total ..)]
  exact h.tag_pack ν

omit c h hn in
/-- Cuts paired after projection. -/
def Pair (C : Chart A) (ν : Digits)
    (u : Sb (s.R.gen (s.tile (rest D ν)))) (w : Sb (A.ar.gen (C.row ν))) : Prop :=
  ∃ v z, A.comp.Tag v z ∧ (s.R.gen.map (s.desk.proj K r.anchor D (rest D ν) ν)).push v = u ∧
    (A.ar.gen.map (C.send ν)).push z = w

lemma Pair.rank {u w} (p : Pair C ν u w) : rk w = rk u := by
  obtain ⟨_,_,t,rfl,rfl⟩ := p
  exact t.rank_push (c.tag h hn)

omit c h hn [PitchAPI] in
lemma Pair.sup {u w v z} (p : Pair C ν u w) (q : Pair C ν v z) :
    Pair C ν (u ⊔ v) (w ⊔ z) := by
  obtain ⟨_,_,p,rfl,rfl⟩ := p
  obtain ⟨_,_,q,rfl,rfl⟩ := q
  exact ⟨_,_,p.sup q,by rw [Mor.push_sup],by rw [Mor.push_sup]⟩

omit [PitchAPI] in
lemma pair_top : Pair C ν ⊤ ⊤ :=
  ⟨_,_,.top _,
    by simp [((h.law.desk.digits ..).proj_epic hn.cut).range],
    by simp [(c.epic hn).range]⟩

omit c in
lemma pair_mark {x} (hx : Admit r D x) :
    Pair C ν (s.ink.mark (rest D ν) x) (C.mark ν x) :=
  ⟨_,_,h.tagged hx,h.law.paint.project hn.cut x,rfl⟩

lemma pair_digit (q w) :
    Pair C ν (s.hand (rest D ν) q w) (C.digit ν q w) :=
  ⟨_,_,h.tag_tooth q (w+ν q), by
    unfold Press.hand
    rw [(h.law.desk.digits ..).proj_digit hn.cut,add_sub_cancel_right],
    (c.digit hn q w).symm⟩

lemma pair_digits (δ) :
    Pair C ν (s.desk.digits K r.anchor (rest D ν) δ) (C.digits ν δ) := by
  unfold Fold.Desk.digits digits
  induction δ.support using Finset.induction with
  | empty =>
    rw [Finset.sup_empty,Finset.sup_empty]
    exact ⟨_,_,.bot _,by simp,by simp⟩
  | insert q _ _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert]
    exact (c.pair_digit h hn q _).sup ih

lemma meter : Meter K.d (rest D ν) (C.digit ν) where
  nonneg := hn.rest_nonneg
  mass := ((c.pair_top h hn).rank c h hn).trans (h.law.meter hn.rest_nonneg).mass
  mono q _ _ e := by
    rw [c.digit hn,c.digit hn]
    exact Mor.push_mono _ (h.root_meter.mono _ (by gcongr))
  len q w := ((c.pair_digit h hn q w).rank c h hn).trans ((h.law.meter hn.rest_nonneg).len q w)
  len_pack he := ((c.pair_digits h hn _).rank c h hn).trans
    ((h.law.meter hn.rest_nonneg).len_pack he)

lemma cost_zero (q w) : A.ar.d _ (C.digit ν q w) = 0 := by
  rw [c.digit hn]
  exact (h.tower.flat 0).d_push_zero _ (h.d_tooth ..)

omit c hn in
lemma join {x y} (hx : Admit r D x) (hy : Admit r D y) :
    C.mark ν (x ⊔ y) = C.mark ν x ⊔ C.mark ν y := by
  rw [mark, h.pad_join hx hy, Mor.push_sup]
  rfl

lemma rank {x} (hx : Admit r D x) : rk (C.mark ν x) = rk (s.ink.mark (rest D ν) x) :=
  (pair_mark h hn hx).rank c h hn

lemma ramp {x} (hx : Admit r D x) (v) (hfit : (r.phase v).cost x ≤ rest D ν) :
    IsRamp (C.stroke ν x) x.mass where
  rk_eq ht := (c.rank h hn (hx.scale ht.2)).trans
    (((PitchAPI.pitch h.law).ramp v hfit).rk_eq ht)
  mono := by
    intro a ha b hb e
    unfold stroke
    rw [← sup_eq_right, ← join h (hx.scale ha.2) (hx.scale hb.2), sup_eq_right.mpr]
    exact fun _ _ => mul_le_mul_of_nonneg_right (max_le_max e le_rfl) (x.nonneg ..)

omit h [PitchAPI] in
lemma send_digit (q w) :
    (A.ar.gen.map (C.send ν)).push (A.tooth q w) = C.digit ν q (w - ν q) := by
  rw [c.digit hn,sub_add_cancel]

variable (hm : FitsCut D μ) (he : ν ≤ μ)
include hm he

omit h [PitchAPI] in
lemma proj_digit (q w) :
    (A.ar.gen.map (C.proj ν μ)).push (C.digit ν q w) = C.digit μ q (w - (μ q - ν q)) := by
  rw [c.digit hn,← Mor.seq_push,← AF.map_seq,c.trans hn hm he,
    c.send_digit hm]
  congr 1
  ring

omit h [PitchAPI] in
lemma proj_epic : (A.ar.gen.map (C.proj ν μ)).Epic := by
  have e := c.epic hm
  rw [← c.trans hn hm he, AF.map_seq] at e
  exact e.of_seq

lemma proj_ker : (A.ar.gen.map (C.proj ν μ)).ker = C.digits ν (μ - ν) := by
  let f := A.ar.gen.map (C.send ν)
  have e (u) : f.push (f.pull u) = u := by rw [Mor.push_pull,(c.epic hn).range,inf_top_eq]
  rw [← e (A.ar.gen.map (C.proj ν μ)).ker,← Mor.ker_seq]
  unfold f
  rw [← AF.map_seq,c.trans hn hm he,c.ker hm,h.root_meter.pack_iSup,
    (A.ar.gen.map _).gc.l_iSup]
  change _ = pack (C.digit ν) (μ-ν)
  rw [(c.meter h hn).pack_iSup]
  exact iSup_congr (fun q => c.send_digit hn q _)

end Chart.Routes
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
