module

public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Calories
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# For Buoys, focusing gives SHOAL with regular Gate. Annual charge calibration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open scoped Topology
open Stereo
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}

variable {U : UFrame I} {F : Face} {p : x.Buttons}
variable {s : ℕ → ℕ} {m : S.Records}

theorem Primed.balance (h : Primed U p s F m) (i : I) : (x i).lamp.Balanced := by
  obtain ⟨_,a⟩ := h.age
  exact a.lamp i

section Lens
variable [Serre.Available.{0}] {J : Type} {T : Theme J} {y : Years K T}
variable {V : UFrame J} {q : y.Buttons} {n : T.Records}
variable {b : U.Branch V} {k : Calendar x b y}

theorem plugged (hx : Primed U p s F m) (hy : Primed V q s F n)
    (h : k.Match m n) : (k.harbor F m n).Plugged :=
  Projector.plugged_of_even _ h.accepts
    (fun i => (hx.balance i).scale) (fun j => (hy.balance j).scale)
end Lens

theorem Primed.calories (h : Primed U p s F m) :
    ∃ v, Calories (m.station U F) (x.lamp m) v ∧ Continuous v := by
  obtain ⟨raw,hr,p⟩ := h.fluid
  refine ⟨fun x => raw (fun c => x c), Calories.of_positive hr rfl zero_lt_one ?_ p ?_, ?_⟩
  · refine tendsto_const_nhds.congr fun i => (h.balance i).scale.symm
  · exact fun _ _ => (one_mul _).symm
  · exact hr.continuous.comp (continuous_pi fun k => Rat.continuous_coe_real.comp (continuous_apply k))

private lemma stickRegular {a : Sticker I} {s : Station I}
    (h : a.Lit s) : ∀ᶠ i in s.U.f, (a.bag i).Regular := by
  filter_upwards [h.strip,h.forMark] with i e f t ht k g
  by_cases b : t ∈ (a.mark i).word
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp b
    simp [Marker.token,f.2.1] at g
  · obtain ⟨_,e⟩ := e t (Finset.mem_sdiff.mpr ⟨ht,b⟩)
    rw [e] at g
    cases g

section Sticker
variable {s : Station I} {M : Machine I} {a : Sticker I} (w : ∀ i, M.N i)

theorem stickSyntax (pad : s.pad = 0) (h : a.Lit s) :
    Clear (D := Unit) s ⟨Batch.word a.bag w,a.fare,fun i => (a.bag i).width,()⟩ ∧
      s.Open (Batch.word a.bag w).use ∧ PIT.Badge s (Batch.word a.bag w) a.mark := by
  refine ⟨⟨h.width.to_approach pad, ?_, ?_⟩, ?_, ?_⟩
  · exact (Batch.use_word a.bag w).symm ▸ h.allowed
  · filter_upwards with i j
    dsimp
    rw [Batch.word_term]
    exact ⟨rfl,rfl⟩
  · rw [Batch.use_word]
    exact ⟨h.roleSpare,stickRegular h⟩
  · filter_upwards [h.marked,h.forMark,h.gate] with i e f g
    exact ⟨fun _ => by rw [Batch.word_term]; exact e.1,f,g⟩

theorem stickSwell (pad : s.pad = 0) (h : a.Lit s) {c : ℝ}
    (t : Tendsto (fun i => (M.bench i).rank (w i) * s.unit a.mark i) s.U.f (𝓝 c)) :
    Swell M s a.fare (Batch.word a.bag w) (fun i => (a.bag i).width) a.mark c := by
  obtain ⟨a1,a2,a3⟩ := stickSyntax w pad h
  simp_rw [← weight_word M a.bag w] at t
  exact ⟨⟨a1,a2,a3,bounded_above t⟩, h.white,t⟩

theorem stickCalibration {p : Lamps M} {vol} (cal : Calories s p vol)
    (h : a.Lit s) (c : ℝ) :
    Tendsto (fun i => (M.bench i).rank (w i) * s.unit a.mark i) s.U.f (𝓝 c) ↔
    Tendsto (fun i => len _ (glow p (.word a.bag w) i)) s.U.f (𝓝 (c * vol a.fare)) := by
  obtain ⟨a1,a2,a3⟩ := stickSyntax w cal.pad h
  let mk : Stamping (Batch.word a.bag w) := fun i _ => a.mark i
  have val : mk.Valid s := a3.mono fun _ d j => ⟨d.1 j,d.2.1.1,d.2.2⟩
  have e : mk.mass s = (fun i => (M.bench i).rank (w i) * s.unit a.mark i) := by
    funext i
    rw [← weight_word M a.bag w, weight, Finset.sum_mul]
    rfl
  rw [← e]
  exact cal.iff ⟨⟨_,h.width,a1.term⟩,a1.allowed,a2.spare⟩ h.white val

theorem stickHas {p : Lamps M} {vol} (cal : Calories s p vol)
    (h : a.Lit s) :
    HasRoom s.U p (.word a.bag w) ↔
      ∃ c, Tendsto (fun i => (M.bench i).rank (w i) * s.unit a.mark i) s.U.f (𝓝 c) := by
  simp_rw [stickCalibration w cal h]
  constructor
  · intro g
    have t := tendsto_bounded g (.of_forall fun _ => (len _).nonneg _)
    refine ⟨limUnder s.U.f (fun i => len _ (glow p (.word a.bag w) i)) / vol a.fare, ?_⟩
    rw [div_mul_cancel₀ _ (cal.pos h.white).ne']
    exact t
  · rintro ⟨_,t⟩
    exact bounded_above t

end Sticker

lemma holds_iff (L : Lot K I) (p) :
    Holds L p ↔ HasRoom L.U L.v.lamp p := Iff.rfl

section
variable {a : Buoy I K}

local notation "loc" => m.station U F
local notation "hb" => x.harbor U F m
local notation "b" => a.batch hb
local notation "Q" => (fun i => Year.rank (x i) (a.aux i) * Station.unit loc a.mark i)
local notation "B" => (fun i => Tokens.width (a.bag i))
local notation "aux" => (fun i => (Year.wires (x i)) (a.aux i))

theorem buoy_valid (hp : Primed U p s F m)
    (f : a.toSticker.Focal loc) {c : ℝ} (t : Tendsto Q U.f (𝓝 c)) :
    a.Valid hb ∧ Swell (x.machine m) loc a.fare b B a.mark c := by
  let y : ∀ i, (x.machine m).N i := aux
  obtain ⟨v,cal,_⟩ := hp.calories
  exact ⟨⟨f, (holds_iff ..).mpr ((stickHas y cal f.toLit).mpr ⟨_,t⟩)⟩,
    stickSwell y cal.pad f.toLit t⟩

theorem Buoy.Valid.swell (a' : a.Valid hb) (hp : Primed U p s F m) :
    ∃ c, Swell (x.machine m) loc a.fare b B a.mark c ∧ Tendsto Q U.f (𝓝 c) := by
  let y : ∀ i, (x.machine m).N i := aux
  obtain ⟨v,cal,_⟩ := hp.calories
  have f : a.toSticker.Focal loc := a'.focal
  obtain ⟨c,t⟩ := (stickHas y cal f.toLit).mp ((holds_iff ..).mp a'.holds)
  exact ⟨c,(buoy_valid hp f t).2,t⟩

end

section Anchor
variable {q : Qty} {y : I → Qty} {d : I → Marker} {c : ℝ}

theorem focal_of_swell {s : Station I} {M : Machine I} {a : Batch M.N}
    (r : s.Retune) (tr : s.trim = RoleSpare s.U) (pad : 0 ≤ s.pad)
    (ha : Swell M s q a y d c) (pos : 0 < c) :
    ∃ B, Sticker.Focal ⟨B,d,q⟩ s ∧ ∀ᶠ i in s.U.f, (B i).width = y i := by
  have t : ∀ᶠ i in s.U.f, ∃ A : Tokens, A ⊆ a.use i ∧ A.width = y i ∧
      (s.K i).Marked A (d i) := by
    filter_upwards [ha.mass.eventually (lt_mem_nhds pos),ha.marked.term,ha.marked.badge]
      with i p h m
    cases isEmpty_or_nonempty (a i).idx
    · simp [weight] at p
    · rename_i x
      obtain ⟨j⟩ := x
      exact ⟨_,a.subset_use i j,(h j).2,m.1 j⟩
  obtain ⟨A,t⟩ := s.U.eventually_exists.mp t
  have sub := t.mono fun _ h => h.1
  have e := t.mono fun _ h => h.2.1
  have m : Mark s q A d :=
    { white := ha.white
      width := Near.from_approach (ha.marked.approaches.congr (e.mono fun _ h => h.symm)) pad
      allowed := ha.marked.allowed.mono sub
      marked := (t.and ha.marked.badge).mono fun _ h => ⟨h.1.2.2,h.2.2.1.1⟩
      gate := ha.marked.badge.mono fun _ h => h.2.2
      trim := tr.symm ▸ ha.marked.regular.spare.mono sub }
  obtain ⟨B,g,u⟩ := ammo r tr m (ha.marked.badge.mono fun _ h => h.2.1.2.1)
  exact ⟨B,g,(u.and e).mono fun _ h => h.1.trans h.2⟩

theorem Primed.anchor {a : Batch (x.machine m).N} (hp : Primed U p s F m)
    (r : (m.station U F).Retune)
    (ha : Swell (x.machine m) (m.station U F) q a y d c) (pos : 0 < c) :
    ∃ t : Buoy I K,
      t.fare = q ∧ t.mark = d ∧ t.Valid (x.harbor U F m) ∧
      Swell (x.machine m) (m.station U F) q (t.batch (x.harbor U F m))
        (fun i => (t.bag i).width) d c ∧
      ∀ᶠ i in U.f, (t.bag i).width = y i ∧
        weight (x.machine m) (t.batch (x.harbor U F m)) i = weight (x.machine m) a i := by
  obtain ⟨B,f,e⟩ := focal_of_swell r rfl le_rfl ha pos
  have w : ∀ᶠ i in U.f, ∃ w, (x i).rank w = weight (x.machine m) a i := by
    filter_upwards [hp.wide] with i h
    rw [weight, ← PIT.rank_bipro]
    exact h _
  obtain ⟨W,w⟩ := U.eventually_exists.mp w
  let t : Buoy I K := ⟨⟨B,d,q⟩,W⟩
  obtain ⟨v,g⟩ := buoy_valid (a := t) hp f (ha.mass.congr' (w.mono fun _ h =>
    congrArg (· * _) h.symm))
  refine ⟨t,rfl,rfl,v,g,(e.and w).mono fun i h => ⟨h.1,?_⟩⟩
  let o : ∀ i, (x.machine m).N i := fun i => (x i).wires (W i)
  exact (weight_word (x.machine m) B o i).trans h.2

end Anchor

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
