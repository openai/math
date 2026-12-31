module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.ShadeEcho
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-! # Wick windows on flat years -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission DG _root_.CategoryTheory Lab Probe

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I}
    {J : Type} {W : UFrame J} {H : J → Type} {Z : ∀ i, UFrame (H i)}
    {S : Theme I} {x : Years K S} {π : (W.bind Z).Reindex U}
    {F : Face} {a : ℚ} {t : Narrow x} {m : S.Records}
    {p : x.Buttons} {s : ℕ → ℕ}
    {σ : Type} {d : σ → ℕ}
    {b : Abacus (x.machine m) ℚ (Line ℚ d)}

open Torches

abbrev rowBill (π : (W.bind Z).Reindex U) (t : Narrow x) (F : Face) (a : ℚ)
    (m : S.Records) (i : J) :=
  (t.pull (π.piece i)).bill (Z i) F a (m.pull (π.piece i))

abbrev rowScene (π : (W.bind Z).Reindex U) (t : Narrow x) (F : Face) (a : ℚ)
    (m : S.Records) (i : J) :=
  (t.pull (π.piece i)).scene (Z i) F a (m.pull (π.piece i))

structure Porch (π : (W.bind Z).Reindex U) (t : Narrow x) (F : Face) (a : ℚ)
    (m : S.Records) (b : Abacus (x.machine m) ℚ (Line ℚ d)) where
  valid : (x.clips π F m).Valid
  pos : 0 < a
  flat : t.Effect U F a m
  row (i) : (t.pull (π.piece i)).Effect (Z i) F a (m.pull (π.piece i))
  wick : t.Wick U F a m b flat
  wicks : ∀ᶠ i in W.f, Nonempty ((t.pull (π.piece i)).Wick (Z i) F a
    (m.pull (π.piece i)) (b.retake (π.piece i)) (row i))

namespace Porch

local notation "C" => x.clips π F m
local notation "h" => head F a
local notation "D" => Clippings.lift C (Heading.eff h)
local notation "bill" => Torches.bill t U F a m

variable (w : Porch π t F a m b)

abbrev first :=
  (t.pane U F a m w.flat b).pre ((C).forget (h).eff)

abbrev last (i) :=
  (t.pull (π.piece i)).pane (Z i) F a (m.pull (π.piece i)) (w.row i) (b.retake (π.piece i))

abbrev middle (i) :=
  ((C).shade i (b.retake (π.piece i)) h (rowBill π t F a m i).reader).post (w.row i).inRoll

def window (i) : Roll.Window (D i) (w.middle i) (w.last i) :=
  ((C).window i _ _ (rowBill π t F a m i)).post _

lemma lit {v u} (l : w.first.live v u) : ∀ᶠ i in W.f, (w.middle i).live v u := by
  refine w.valid.lit bill h b ?_ (fun i => (rowBill π t F a m i).reader) v u l
  intro z d g
  filter_upwards with t ht e
  change Live F a z d at g
  change F.supports t at ht
  refine ⟨⟨?_,fun i => add_nonneg (g.white.nonneg i) (e i),?_⟩,g.nonneg,g.le.trans ?_⟩
  · intro i hi
    simp [g.white.supports i hi, ht i hi]
  · intro r hr
    obtain ⟨i,hi⟩ := g.white.positive r hr
    exact ⟨i,add_pos_of_pos_of_nonneg hi (e _)⟩
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (e i))
      w.pos.le

abbrev works (i) :=
  Nonempty ((t.pull (π.piece i)).Wick (Z i) F a (m.pull (π.piece i)) (b.retake (π.piece i)) (w.row i))

def hook {v k} (l : w.first.live v k) :
    Heart.Hook W Z U (dyes x) π.piece (w.first.obj v k) (fun i => (w.middle i).obj v k)
      (ambient x m ((C).raw bill h b v k))
      ((t.office F a m).dayRoom ((C).raw bill h b v k)) where
  pin := w.wick.beam l
  ok i := w.works i ∧ (D i).ok v ∧ (w.middle i).live v k
  often := w.wicks.and (((w.valid.total (h).eff).ok v).and (w.lit l))
  row i g := g.1.some.beam (c := (D i).obj v g.2.1) g.2.2

variable (tr : Heart.Truss W Z U (dyes x) π.piece)

def coils : Heart.Coils W tr.E w.first w.middle where
  clasp v := (w.hook v.live).clasp tr
  rel := by
    intro c d e
    cases e with
    | @map x k r y s f =>
      refine Heart.Hook.rel tr (w.hook y) (w.hook s)
        (w.wick.map f y s) ?_
      filter_upwards with i g u
      exact g.1.some.map (c := (D i).obj x g.2.1) f g.2.2 u.2.2
    | @stroke x x' k y s e =>
      refine Heart.Hook.rel tr (w.hook y) (w.hook s)
        (w.wick.stroke (((C).forget (h).eff).map e) k y s) ?_
      filter_upwards [(w.valid.total _).has e] with i m g u
      have z := g.1.some.stroke ((D i).map e m g.2.1 u.2.1) k g.2.2 u.2.2
      cases e <;> exact z

def box : Fenestration W tr.E D w.first w.last w.middle where
  total := w.valid.total _
  window := w.window
  lit _ _ := w.lit
  coils := w.coils tr

end Porch

lemma porch [Finite σ] [Service] [SwitchgearAPI] [HarborCore] [Bare.Hand] [OpenWater]
    {l : Stencil σ (Option F)}
    (k : (x.clips π F m).Valid) (g : Spread π p s F a t m)
    (flat : b.Valid (t.bill U F a m) l 1 (.id _))
    (rows : ∀ᶠ i in W.f, (b.retake (π.piece i)).Valid (rowBill π t F a m i) l 1 (.id _)) :
    Nonempty (Porch π t F a m b) := by
  obtain ⟨_,⟨w⟩⟩ := g.left.wick flat
  have : ∀ C D : Ac.{0}, Nonempty (AF C D) := fun C D =>
    ⟨⟨fun _ => 0, fun _ => 0, by simp [Mor.aid_zero], by simp, by simp⟩⟩
  let row (i) := Classical.epsilon fun L =>
    Nonempty ((t.pull (π.piece i)).Wick (Z i) F a (m.pull (π.piece i)) (b.retake (π.piece i)) L)
  exact ⟨k,g.left.choose_spec.lit.pos,_,row,w,(g.right.and rows).mono fun _ h =>
    Classical.epsilon_spec (h.1.wick h.2)⟩

abbrev Clipped (π : (W.bind Z).Reindex U) (t : Narrow x) (F : Face) (a : ℚ)
    (m : S.Records) (z) :=
  (t.scene U F a m).Dense z ((x.clips π F m).forget (head F a).eff)

abbrev Casts (π : (W.bind Z).Reindex U) (t : Narrow x) (F : Face) (a : ℚ)
    (m : S.Records) (z) :=
  (x.clips π F m).Emulates (eff := (head F a).eff) (t.venue U F a m z)
    (Catalog.family W (fun i => (rowScene π t F a m i).sec z))
    ((t.scene U F a m).gen z) (fun i => (rowScene π t F a m i).gen z)

section
variable [Service] [SwitchgearAPI] [HarborCore] [Bare.Hand] [OpenWater]
    [CastLaw] [CanvasLaw] [Test.RFLaw] [PackLaw] [PileLaw]

lemma cast_window [Fintype σ] {l : Stencil σ (Option F)} {z}
    (g : Spread π p s F a t m)
    (tr : Heart.Truss W Z U (dyes x) π.piece)
    (k : (x.clips π F m).Valid)
    (dense : Clipped π t F a m z)
    (flat : b.Valid (t.bill U F a m) l 1 (.id _))
    (rows : ∀ᶠ i in W.f, (b.retake (π.piece i)).Valid (rowBill π t F a m i) l 1 (.id _))
    (cover : l.Covers (wedge F a).cone)
    (enters : l.route.Enters (orthant σ) (wedge F a).cone) :
    ∃ G, Casts π t F a m z G := by
  obtain ⟨w⟩ := porch k g flat rows
  have f := g.left.life.polished
  have := g.ci
  have high := flat.high f.toStocked enters
  have bench : ∀ᶠ i in W.f, ((rowScene π t F a m i).sec z).P.Bench (F.light s) :=
    g.right.mono fun _ h => h.life.polished.valid.bench z
  have bands := Catalog.tiny_band (w.box tr).total bench
    (g.right.mono fun _ h => h.life.polished.valid.tiny z)
  refine ⟨_, (w.box tr).echo tr.scales cover (fun v =>
    high (((x.clips π F m).forget _).obj v))
    (((f.feeds z flat).post (J := lampHouse U x) w.wick.scales one_pos).pre _)
    dense f.valid.ready (f.valid.bench z) bench bands tendsto_const_nhds ?_⟩
  filter_upwards [w.wicks,g.right,rows] with i hw h row
  exact (h.life.polished.feeds z row).post hw.some.scales one_pos

lemma Spread.casts [Forge.DialLaw] (g : Spread π p s F a t m) {z}
    (tr : Heart.Truss W Z U (dyes x) π.piece)
    (k : (x.clips π F m).Valid)
    (dense : Clipped π t F a m z) :
    ∃ G, Casts π t F a m z G := by
  have f := g.left.choose_spec
  have p := f.lit.pos
  have n := f.age.nonempty
  obtain ⟨_,u,v⟩ := spread_program g (fan_live f.lit.unary p)
  exact cast_window g tr k dense u v (fan_covers n p) (fan_enters n p)

end
end OAI.NumberTheory.Langlands.LatticeModifications.XP
