module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Tone
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart.Routes
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Relay
import OAI.NumberTheory.Langlands.PrismScore

/-! Horizontal chords and lawful charts. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick

lemma image_cert {J J' : Ac} [Abel J] [Measured J] [LengthComplete J]
    [Abel J'] [Measured J'] [LengthComplete J']
    {x y : J} {x' y' : J'}
    {D : Degree (Sb x)} {E : Degree (Sb x')}
    {C : Compress D E} {p : Mor x y} {q : Mor x' y'}
    {f f' a} (ha : C.Rec a) (e : Images p a f) (e' : Images q (C.S a) f') :
    Cert C p q f f' :=
  .of_single ha e.ge_le (fun t => (e' t).ge)

lemma meanLaw {V : Type} {n : V → ℝ} {R : AR n} {S : R.Stationary}
    {x v} (B : R.Room S v x) : B.MeanLaw := by
  intro _ hg
  simpa only [B.rk_zero, sub_zero] using (B.prism.sends_bounded hg).rk_sub

variable {K P : GField} {r : Request K P} {s : Press r} {D : ℝ} {Ω : Type}
  {A : Source s Ω D}

namespace Chart.Routes

variable {C : Chart A} (c : C.Routes) [PitchAPI]
  {l : Panel.Law Ω} (h : A.Good l)
  {ν : Digits} (hn : FitsCut D ν)

local notation "eps" => s.desk.proj K r.anchor D (rest D ν) ν
local notation "eps'" => C.send ν

include c h hn

lemma relay (v) :
    Relay (A.resonance v) (s.rooms v (s.tile (rest D ν))) (A.rooms v (C.row ν)) eps eps' where
  flat := h.law.flat
  flat' := h.tower.flat 0
  epic := (h.law.desk.digits ..).proj_epic hn.cut
  epic' := c.epic hn
  mean := meanLaw _
  mean' := meanLaw _
  small := meanLaw _
  small' := meanLaw _
  ker := (c.tag h hn).rank.symm
  head := by
    obtain ⟨a,ha,e,e'⟩ := c.tag h hn
    exact ⟨a,ha,e.le,e'.ge⟩
  tail := by
    rw [(h.law.desk.digits ..).proj_ker hn.cut (rest_total ..)]
    obtain ⟨q,hq⟩ := (h.law.meter h.width.le).complement hn
    obtain ⟨a,ha,e,_⟩ := h.tag_tooth q (rest D ν)
    exact ⟨a,ha,e.symm ▸ hq⟩

local notation "cert" => Cert A.comp (s.R.gen.map eps) (A.ar.gen.map eps')

lemma cert_cue {x} (hx : Admit r D x) (T : ℝ) :
    cert ((s.ink.cue (rest D ν) x).scale T) ((C.cue ν x).scale T) := by
  have ha := h.calibrated hx
  refine image_cert (A.comp.rec_scale ha T)
    ((h.law.cue_projects hn.cut x).scale ((h.law.desk.digits ..).proj_epic hn.cut) T) ?_
  rw [A.comp.scale (A.comp.rec_bounded ha), (h.cuts hx).eq]
  exact Images.scale (.ramp (c.epic hn) (fun _ => rfl)) (c.epic hn) T

lemma cert_digit (q) {w} (hw : w ∈ Set.Icc 0 (rest D ν)) (T : ℝ) :
    cert ((whistle (s.hand (rest D ν)) q w).scale T)
      ((whistle (C.digit ν) q w).scale T) := by
  have hw' : w + ν q ∈ Set.Icc 0 D :=
    ⟨add_nonneg hw.1 (hn.nonneg q), (add_le_add hw.2 (Digits.le_total hn.nonneg q)).trans_eq
      (rest_total ..)⟩
  have e := Images.tone ((h.law.desk.digits ..).proj_epic hn.cut)
    (h.law.meter h.width.le) (h.law.meter hn.rest_nonneg) q
    ((h.law.desk.digits ..).proj_digit hn.cut q) hw hw' T
  have ha := h.whistle_rec q hw'
  have hr : A.comp.Rec (tone (s.hand D) q (w+ν q)) := A.comp.rec_scale ha _
  refine image_cert (A.comp.rec_scale hr _) e ?_
  rw [A.comp.scale (A.comp.rec_bounded hr),tone,
    A.comp.scale (A.comp.rec_bounded ha), h.signal_whistle q hw']
  exact Images.tone (c.epic hn) h.root_meter (c.meter h hn) q (c.send_digit hn q) hw hw' T

lemma chord (v) : ∃ b, C.Resonates ν v b := by
  let a := c.relay h hn v
  refine ⟨a.chord,?_,?_,?_⟩
  · rw [a.cert_chord]
    exact c.cert_cue h hn
  · rw [a.cert_chord]
    exact c.cert_digit h hn
  rw [a.cert_chord]
  intro δ hd T
  exact certify_pack (h.law.meter hn.rest_nonneg) (c.meter h hn)
    (Cert.constant (c.epic hn) 0) Cert.sup δ T
    (fun q => c.cert_digit h hn q ⟨hd.nonneg q,hd.le_width q⟩ T)

omit hn in
lemma law : C.Law where
  head hn := by
    rw [c.ker hn]
    obtain ⟨a,ha,hp,hq⟩ := h.tag_pack _
    exact ⟨a,ha,hp,hq.symm⟩
  dye hx := h.dye hx
  len hn := by
    have e := (c.meter h hn).mass
    rw [Sb.rk_eq,Length.sb_top] at e
    exact e
  epic hn := c.epic hn
  zero _ := by rw [mark,h.pad_base,Mor.push_bot]
  join _ _ _ hx hy := join h hx hy
  mono_digit hn := (c.meter h hn).mono
  len_digit hn := (c.meter h hn).len
  len_digits hn _ he := (c.meter h hn).len_pack he
  d_digit hn := c.cost_zero h hn
  d_digits hn := degree_pack (h.tower.flat 0) (c.cost_zero h hn)
  rank hn _ hx := c.rank h hn hx
  plus hn _ hx δ _ := ((pair_mark h hn hx).sup (c.pair_digits h hn δ)).rank c h hn
  ramp hn _ hx := c.ramp h hn hx
  chord hn := c.chord h hn
  proj_epic hn := c.proj_epic hn
  send_proj hn := c.trans hn
  proj_ker hn := c.proj_ker h hn
  proj_digit hn := c.proj_digit hn
  proj_mark hn hm he x := by rw [mark,← Mor.seq_push,← AF.map_seq,c.trans hn hm he]; rfl
end Chart.Routes

public theorem lawful_chart [PitchAPI] {l : Panel.Law Ω} (h : A.Good l) :
    ∃ C : Chart A, C.Law := by
  obtain ⟨C,c⟩ := Chart.exists_routes h
  exact ⟨C,c.law h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
