module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Gala
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat

/-!
# Playbill

Deliver to Precursor a letter with readings of an audible script.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}
open Table

namespace Letters
variable {A : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} {P : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces A} {t : Terrain} {L : ℝ}
variable {T : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape P L}

def still (x : Letter t T) := { x with l := fun i W _ => x.l i W 0 }

lemma bill [A.Full] {x : Letter t T} (h : x.Bill) : (still x).Bill := h

lemma travels [A.Full] {x : Letter t T} (h : x.Travels) : (still x).Travels :=
  ⟨h.larger,h.rad⟩
end Letters

def Festival.terrain (f : Festival m s) : Terrain where
  L := crumb/2
  L_pos := half_pos crumb_pos
  L_le := by norm_num [crumb]
  good := f.S
  good_cofinite := f.season.cof
  N := m.period f.n
  N_pos := Inverse.pitchPeriod_pos ..

abbrev scopeWin {t : Terrain} (W : Glass t) : Window := ⟨W.p,W.a,W.b,W.lt⟩
variable {ι : Type} [Finite ι] (z : Choir m s ι)

theorem live (W : Glass z.terrain) : (scopeWin W).p ∈ z.S := W.p.property

namespace Gala

open ArithmeticIntersections

variable {z} {j : I → ℕ} {b : I → Bins} (a : Gala z j b)
variable [Gr.VelocityKit]

def letter (d : z.Lyric) (t : ℝ) : Letter z.terrain a.t where
  g i := (a.dOut i.broad d).ge t
  l i W l := (a.wOut i.broad (live z W) l d).ge t

/-- As `letter` except deliver wet at viewing pitch only. -/
def still (d : z.Lyric) (t : ℝ) : Letter z.terrain a.t :=
  Letters.still (a.letter d t)

variable {d : z.Lyric} (h : z.Sung j d) (t : ℝ)
include h

lemma bill : (a.letter d t).Bill := by
  intro ε he l hl _ _
  obtain ⟨K,p,k⟩ := a.ticket h t he hl
  exact ⟨K,p,fun i W e => k i.broad e.ge (live z W)⟩


lemma travels : (a.letter d t).Travels := by
  have r := a.good.travels (z.score j d) t
  constructor
  · intro _ _ _ f g k
    exact r.larger g f k (a.level_d h g _) (a.level_d h f _)
  · intro p _ _ _ f g k
    exact r.rad p f k (a.level_d h g _) (a.level_d h f _)

lemma currents : (a.letter d t).Currents := by
  have r := a.good.travels (z.score j d) t
  constructor
  · intro W l _ _ _ f g k
    simp only [letter, a.level_w h]
    exact r.largerWet _ _ (z.open_sky (live z W)) g f k
  · intro W l _ _ _ _ f g k
    simp only [letter, a.level_w h]
    exact r.cross _ _ (z.open_sky (live z W)) g f k
  · intro W l _ _ _ _ f g ne k
    simp only [letter, a.level_w h]
    exact r.away _ _ (z.open_sky (live z W)) f k ne
  · intro i p l _ _ _ _ ab cd k n
    simp only [letter, a.level_w h]
    exact r.slide ab cd l (z.open_sky p.property) i.broad k n


lemma moves : (a.letter d t).Moves := by
  intro i p l x y u v xy uv k
  have e : Arith.width x y = Arith.width u v := by
    rw [Arith.width,Arith.width,k]
  let P := a.B.P
  have := a.good.tape.places.spec (Set.mem_univ p.val)
  refine ⟨_,fun z => (P.place p).deg_translate e z,
    ((P.place p).translate e _).map_inf, ((P.place p).translate e _).map_sup,
    (P.spec p).translate_sp e _,?_⟩
  simp only [letter,a.level_w h]
  exact (a.good.travels _ _).move xy uv l e (z.open_sky p.property) i.broad

lemma still_bill : (a.still d t).Bill := Letters.bill (a.bill h t)

lemma still_travels : (a.still d t).Travels :=
  Letters.travels (a.travels h t)

omit h


end Gala

namespace Choir

abbrev Fixed := ∀ i, (z.flute i).Tag

def fix (D : z.Fixed) : z.Lyric := fun i _ => D i

def FixedLaw (D : z.Fixed) (v) :=
  (z.rig (fun _ => Unit)).Gauss (fun i _ => D i) v

def mark (D : z.Fixed) (t : ℝ) (i) := ((z.flute i).mount (D i)).ge t

end Choir

namespace Podium.Screened
variable {z} {p : Podium z}
variable {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] {b : I → Bins}
variable (x : p.Screened M b) [Gr.VelocityKit]
open _root_.MeasureTheory ProbabilityTheory

lemma fixed {D : z.Fixed} {v} (h : z.FixedLaw D v) (hp : 0 < v) (t : ℝ) :
    x.a.Read (fun i => (p.X i).st (z.mark D t i)) ((x.voice.out (fun i _ => D i)).ge t) ∧
    Tendsto (fun i => rk (z.mark D t i)) U.f
      (𝓝 ((gaussianReal 0 v.toNNReal).real (Set.Ici t))) := by
  let d : p.b.End := fun i _ => D i
  have g : p.b.Gauss d v := by
    obtain ⟨r,k,w⟩ := h
    exact ⟨r,k,w.mono fun i l => ⟨l.1, fun _ => l.2 ()⟩⟩
  have o : x.voice.ok d := x.voice.ok_const fun _ _ _ => rfl
  have l := x.voice.law o g
  have a := x.warm.approx g
  have n : (x.a.vel (p.see d)).law = _ :=
    (x.tuned.toSound.law (x.write o g)).trans l
  have : NullSingletonClass (gaussianReal 0 v.toNNReal) :=
    nullSingletonClass_gaussianReal (by positivity)
  have read : x.a.Read (fun i => (p.X i).st (z.mark D t i)) ((x.voice.out d).ge t) := by
    have e : ∀ᶠ i in U.f, (p.X i).st (z.mark D t i) = (p.see d i).ge t := by
      filter_upwards [x.warm.sound] with i s
      simp [see,d,Choir.mark,s.1.draw_const]
    rw [GradeAccess.Read, x.tuned.congr e]
    exact x.tuned.read_play a (o g) (by rw [n, measure_singleton])
  refine ⟨read,?_⟩
  rw [←l, Score.law_real_Ici]
  refine (x.tuned.rank read).congr' ?_
  filter_upwards [x.warm.sound] with i s
  simp [s.2]

end Podium.Screened


namespace Gala
variable {z} {j : I → ℕ} {b : I → Bins} (a : Gala z j b)
variable [Gr.VelocityKit]
open ProbabilityTheory

lemma backed {D : z.Fixed} {v} (h : z.FixedLaw D v) (hp : 0 < v) (t : ℝ) :
    (a.letter (z.fix D) t).Backed ((gaussianReal 0 v.toNNReal).real (Set.Ici t)) := by
  obtain ⟨y,k⟩ := a.good.plinth (z.mark D t)
  refine ⟨y,k.clear,?_,k.rad,?_,?_⟩
  · intro w hw
    let X : Crumb := ⟨⟨0,crumb,crumb_pos,(sub_zero _).le⟩,1,zero_lt_one⟩
    exact tendsto_nhds_unique (k.rank hw) (((a.dry (show X.mass < X.mass + 1 from
      lt_add_one _)).fixed h hp t).2.mul_const w)
  · intro i
    obtain ⟨x,r,l⟩ := k.dry i.broad
    have e := (a.dry i.broad).tuned.le
      ((a.dry i.broad).fixed h hp t).1 r (Eventually.of_forall fun _ => le_rfl)
    exact le_trans (show ((a.letter _ t).g i).val ≤ x.val from e) l
  · intro i W l
    have r := ((a.wet (live z W) i.broad).fixed h hp t).1
    have e : ((a.letter (z.fix D) t).l i W l) =
        a.c.glaze i.w i.box (scopeWin W)
          (fun i' => ((z.wet j i.box (scopeWin W)).X i').st (z.mark D t i')) :=
      Eq.symm r
    rw [e]
    exact k.wet _ (z.open_sky (live z W)) i.broad

end Gala
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

