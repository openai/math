module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Star
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Vision
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Readout
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Dyads
import OAI.NumberTheory.Langlands.WeightMonodromy.GridRotor
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cabinet.CabinetBeam
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe.ProbePole

/-!
# Showing primitive graphs
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Vision

open Langlands

open Langlands.EN Sight ArithmeticGeometry.Langlands.Adic Langlands.PageMatrix
open Langlands.BTProb Patchbay Run.Patrol
open scoped Langlands.Ac

variable [Env] {r : Run} {b : Bay r} {A : r.Patrol}
  (sm : SmoothingAPI.{0})

def raylet {i} (x : A.Beam i) : Raylet (A.passive.sys i) := ⟨x.flag, x.rect sm⟩

lemma beam_probed {i} {d : Drift r.P.p}
    {f : d.T.X → Mor (A.port i) (A.port i)}
    (hf : WChip.Probed d (A i).chip f) (h : ∀ x, VReg (f x))
    [ProbeAPI] :
    ∃ key : Probe (r.Page i) d, ∀ x w, (A i).bank.Beam key x w
      ((raylet sm (Beam.ofOp .pos (f x) (h x))).flag w) := by
  obtain ⟨q, e, eq, hp⟩ := hf
  refine ⟨q, fun x w => ?_⟩
  have path : (A i).path q x =
      fun t => (A i).screen.view ((A.poles i).pt .pos (f x) t) := by
    funext t; rw [Cabinet.path, Cabinet.ray, q.ray_eq _ _ e eq, hp]; rfl
  have bh := (A i).beam sm q x w
  rw [Cabinet.flag, path] at bh
  exact bh

variable [SortTheorem] [UltraResults] [CutRepAPI] [PatchTheorem] [PigmentTheorem]
  (v : b.Vision A) {s : b.Routing A.passive} (hs : s.Sound)

include hs in
lemma shows (a) (f : ∀ k, v.text k) (x : Train b A)
    (hp : ∀ k, v.Paid k a (f k) x)
    {z : b.Sketch} (hz : ∀ k θ, z k θ = ((v.story s).book k θ).pt a (f k)) :
    Shows s (fun i m => raylet sm (x i m)) z := by
  intro k θ hr
  obtain ⟨w, hz', hw⟩ := v.witness s k θ hs hr (hp k)
  exact ⟨w, hw, (hz k θ).trans hz'⟩

variable {J K : Type} [Fintype J] [Fintype K]

include hs in
lemma still (a) {e : J ↪ r.C.I} (p : PivotPen r.kit r.C.side b.Mark e)
    {z : b.Sketch}
    (hz : ∀ k θ, z k θ = ((v.story s).book k θ).pt a
      (p.cols ((v.story s).post k) * prj (R := _) e))
    (sm : SmoothingAPI.{0}) :
    Still s z := by
  refine ⟨_, shows sm v hs a _ _ (fun k => v.pay_chart s a p.dyad k (p.dyad_idem _)) ?_⟩
  intro k θ
  rw [hz, PivotPen.dyad_mat]

variable {c : Bool}

local notation "well" => A.spring b.W₁
local notation "F" i:arg c:arg => K → J → Mor (Well.chipPort well i c) (Well.chipPort well i c)

def lens (P : PairBlk r c J K) {i} (f : F i c) : Raylet (A.passive.sys i) :=
  raylet sm (Beam.ofOp .pos _ ((P.rotor i).idem_sail f).vreg)

include hs in
lemma shows_graph (P : PairBlk r c J K) (f : ∀ i, F i c)
    (L : ∀ k, Matrix K J ((v.page k).R b.Mark))
    (hl : ∀ k d j, L k d j = (v.page k).bead b.Mark (fun i _ => f i d j)) :
    Shows s (fun i _ => lens sm P (f i))
      (fun k θ => ((v.story s).book k θ).cpos (graph P.a P.d (L k))) := by
  classical
  have he (k) := P.apart.prj_graph (L k)
  refine shows sm v hs .pos _ _ ?_ (fun k θ => SplitBook.cpos_split _ (he k))
  intro k
  exact v.pay_load k .pos _ (idem_of_split (he k)).vreg _
    (fun i _ => (P.rotor i).sail (f i)) (fun _ _ _ _ => rfl)
    ((v.page k).act_graph b.Mark P _ (hl k))

local notation "sensors" => (fun i => Cabinet.bank (A i))

variable [ProbeAPI]

omit [SortTheorem] [UltraResults] [CutRepAPI] [PatchTheorem] [PigmentTheorem] in
lemma drives {d : ℕ → Drift r.P.p} (P : PairBlk r c J K)
    (f : ∀ i, (d i).T.X → F i c)
    {z : Path d → b.Sketch}
    (hz : ∀ x, Shows s (fun i _ => lens sm P (f i (x i))) (z x))
    (hp : ∀ i, WChip.Probed (d i) (A i).chip (fun x => (P.rotor i).sail (f i x))) :
    Driven s sensors d z := by
  right
  exact ⟨fun i x _ => lens sm P (f i x), hz, fun i _ => beam_probed sm (hp i) _⟩

include hs sm

lemma drives_dye (P : PairBlk r c J K)
    (d : ℕ → Drift r.P.p)
    (L : ∀ i, (d i).T.X → Matrix K J (Paint r.P.p (r.P.sheet c)))
    (hl : ∀ i j k, Paint.Analytic (d i).T (fun y => L i y j k)) :
    Driven s sensors d (fun x =>
      (v.story s).dyeGraph P.a P.d c (Matrix.of fun j k i => L i (x i) j k)) := by
  let f : ∀ i, (d i).T.X → F i c :=
    fun i x j k => (well).color c i (L i x j k)
  have hz (x : Path d) : Shows s (fun i _ => lens sm P (f i (x i)))
      ((v.story s).dyeGraph P.a P.d c (Matrix.of fun j k i => L i (x i) j k)) :=
    shows_graph sm v hs P _ _ (fun k j l =>
      ((v.page k).bead_dye b.Mark v.path c (fun i => L i (x i) j l)).symm)
  by_cases hp : (r.P.sheet c).ell = r.P.p
  · refine drives sm P f hz (fun i => ?_)
    let : PPow r.P.p (r.Chip i c) := WChip.ppow _ _ hp
    exact (P.rotor i).probed_sail (f i) (fun j k =>
      WChip.Spray.palette ((well).chip i) (r.sample b.W₁ i) _ _ hp (hl i j k))
  · left
    by_cases h : IsEmpty (Path d)
    · exact ⟨fun _ _ => lens (b := b) sm P (fun _ _ => 0), fun y => isEmptyElim y⟩
    obtain ⟨x⟩ := not_isEmpty_iff.mp h
    refine ⟨fun i _ => lens sm P (f i (x i)), fun y => ?_⟩
    have e (i) : f i (x i) = f i (y i) := by
      funext j k
      unfold f Well.color
      rw [WChip.palette_away _ _ _ hp, WChip.palette_away _ _ _ hp,
        (hl i j k).away _ (y i)]
    simpa only [e] using hz y

def inkRow {i} (L : r.Radius → Matrix K J (AinfC r.P.p)) : F i false :=
  fun j k => ((well).chip i).paint (r.sample b.W₁ i) (r.First i)
    (fun l => L (r.radius i l) j k)

omit [ProbeAPI] in
lemma shows_stripe (P : PairBlk r false J K)
    (L : ℕ → r.Radius → Matrix K J (AinfC r.P.p)) :
    Shows s (fun i _ => lens sm P (inkRow (b := b) (L i)))
      ((v.story s).stripeGraph P.a P.d (Matrix.of fun j k i l => L i l j k)) :=
  shows_graph sm v hs P _ _ (fun k j l =>
    ((v.page k).bead_stripe b.Mark (fun i m => L i m j l)).symm)

public theorem star : (v.story s).Star s sensors where
  plus := @fun _ _ e => by
    classical
    refine still v hs .pos (PivotPen.axes _ _ e) ?_ sm
    intro k θ; rw [PivotPen.axes_cols]
    exact SplitBook.cpos_split _ (prj_inc _)
  minus := @fun _ _ e => by
    classical
    refine still v hs .neg (PivotPen.axes _ _ e) ?_ sm
    intro k θ; rw [PivotPen.axes_cols]
    exact SplitBook.cneg_split _ (prj_inc _)
  stamp := @fun _ _ _ _ _ _ h L => by
    classical
    refine still v hs .pos (PivotPen.stamped _ _ h L) ?_ sm
    intro k θ; rw [PivotPen.stamped_cols]
    exact SplitBook.cpos_split _ (h.prj_graph _)
  dye := @fun _ _ _ _ e l h c he hl => drives_dye sm v hs ⟨e, l, he, hl, h⟩
  stripe := @fun J K _ _ e l h he hl d L analytic => by
    let P : PairBlk r false J K := ⟨e, l, he, hl, h⟩
    let f : ∀ i, (d i).T.X → K → J → Mor (Well.chipPort well i false) (Well.chipPort well i false) :=
      fun i x => inkRow (L i x)
    refine drives sm P f (fun x => shows_stripe sm v hs P (fun i => L i (x i))) (fun i => ?_)
    exact (P.rotor i).probed_sail (f i) (fun j k =>
      WChip.Spray.painted ((well).chip i) (r.sample b.W₁ i) _ (a := fun x l => L i x (r.radius i l) j k)
        (fun _ => analytic i _ j k))
  stripes := @fun J K _ _ e l h he hl α L => by
    let P : PairBlk r false J K := ⟨e, l, he, hl, h⟩
    exact ⟨fun i x _ => lens sm P (inkRow (b := b) (L i x)),
      fun x => shows_stripe sm v hs P (fun i => L i (x i))⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Vision
