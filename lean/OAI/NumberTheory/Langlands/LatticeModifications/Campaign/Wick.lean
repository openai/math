module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Flash

/-!
# Ordinary spark

Alarm and comparator receipts imply the flux-spark hypothesis.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Wall Scene Sampling Filter Set _root_.Topology Gale

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges} {P : Reserve}
  {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots} {L : Lens C}

open MulOpposite
variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  [SMul J C.Strings]
  {M : Landing l B D} {G : Plaques J D} {h g : Sticker G C.Strings} {α : G.Stone}
  {β : I → ℝ} {ω : Arrays S a.slots} {H : ℝ} {s : Skyfall r U a ω β H}

namespace Skyfall.Stock

variable {x : ∀ i, r.poses a i} (e : s.Stock w hv L x)

def flux : Flux w.scene C where
  rep i := (w.scene i).rep C
  u := e.u
  trace := univ

lemma ripple [MatchAPI] (t : Trained r a U P w hv L) {c₀} (steady : L.Steady c₀) :
    ∃ K, C.Ripple U w.scene L.b K L.w e.u univ := by
  obtain ⟨K,hK⟩ := steady.bounded
  refine ⟨-K-1,ripple_of_print t.harbor t.close ⟨?_,?_⟩ e.prints ?_⟩
  · simp
  · simp
  · intro n
    filter_upwards [e.price n 1 one_pos,s.nonneg] with i price pos _ _ z hz _
    linarith [abs_le.mp (price z hz),pos (w.put hv (x i) z),
      abs_le.mp (hK ((w.scene i).rep C z))]

lemma bounded_cross (w : Watcher r.v Q) (y : C.Strings) {d} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ i z, CrossNear (.const d) y z → (w.scene i).Bounded z n := by
  obtain ⟨m,hm⟩ := C.exists_bounded y
  filter_upwards [eventually_ge_atTop m.toNat] with n hn i z hz
  exact ((hz.bounded_same hd).mp hm).weaken (by omega)

lemma crossing (y : C.Strings) {d} (hd : 0 < d) (ε) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ z, CrossNear (.const d) y z →
      |e.flux.charge L i z - s.rain i (w.put hv (x i) z)| ≤ ε := by
  obtain ⟨n,hn⟩ := (bounded_cross w y hd).exists
  exact (e.price n ε he).mono fun i h z hz => h z (hn i z hz)

end Skyfall.Stock

open Skyfall

lemma Watcher.arrive_lim (t : Trained r a U P w hv L)
    {x : ∀ i, r.poses a i} {n}
    (hx : ∀ i, Sounding.ord.Tested (w.side hv) n (x i)) :
    ∃ y : C.Strings, ∀ᶠ i in U.f, CrossNear (.const ((n:ℝ)+1)⁻¹) y (w.strings hv i (x i)) := by
  obtain ⟨S,h⟩ := w.arrive hv t.valid.v t.sees n
  by_contra! fail
  obtain ⟨i,h,hn⟩ := (h.and ((eventually_all_finset S).mpr fun y _ => fail y)).exists
  obtain ⟨y,m,g⟩ := h _ (hx i)
  exact hn y m g.symm

lemma Sounding.from_anchor (o : Sounding) :
    ∃ d > 0, ∀ (side : ℕ → Bool) n i (x : r.poses a i),
      x.Anchored d n → o.Tested side n x := by
  have small (n : ℕ) : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  cases o with
  | depth d =>
    exact ⟨max d 1,by positivity, fun _ _ _ _ h => h.mono (le_max_left ..) le_rfl⟩
  | deep => exact ⟨1,one_pos,fun _ _ _ _ _ => trivial⟩
  | home => exact ⟨1,one_pos,fun _ _ _ _ h => h.mono (small _) le_rfl⟩
  | ord => exact ⟨1,one_pos,fun _ _ _ _ h z => h.mono (small _) le_rfl z _⟩

-- Convert money units back and forth.
lemma eventual_lower_cash {b c : ℝ} (hw : Tendsto β U.f (𝓝 1)) (bc : b < c) :
    ∀ᶠ i in U.f, b < β i * c :=
  (hw.mul_const c).eventually (lt_mem_nhds (by simpa))

lemma Skyfall.High.to_static {E} {c} (h : s.High E c) (hw : Tendsto β U.f (𝓝 1))
    (b) (bc : b < c) :
    ∀ᶠ i in U.f, ∀ x, ⟨i,x⟩ ∈ E → b ≤ s.rain i x := by
  obtain ⟨q,l,g⟩ := exists_between bc
  filter_upwards [h q g,eventual_lower_cash hw l] with i hi lt x hx
  exact lt.le.trans (hi x hx)

namespace Skyfall.Alarm

-- Notation wrapper would carry lots of parameters; use the alarm type directly.
variable {k : D → C.Strings → ℝ}
  (v : s.Alarm (w.roll r a hv C M .ord) k)

lemma rights : ∃ n, ∀ i, r.Allows a n i (v.site i) :=
  v.repr.imp fun _ f i => (f i).1

lemma supports i : v.label i ∈ M.support := by
  obtain ⟨n,f⟩ := v.repr
  exact (f i).2.2.1

lemma scan i : M.label (v.label i) = w.label hv i (v.site i) := by
  obtain ⟨n,f⟩ := v.repr
  exact (f i).2.2.2.1

lemma lower {o c₀} (t : Trained r a U P w hv L)
    (hw : Tendsto β U.f (𝓝 1))
    (reads : s.Reads (w.roll r a hv C M o) g.atD)
    (gg : g.Regular C.ball c₀)
    (focus : Tendsto (G.diagram ∘ v.label) U.f (𝓝 α))
    (e : s.Stock w hv L v.site) (y : C.Strings) (ε) (he : 0 < ε) :
    ∃ d, ∀ᶠ i in U.f, ∀ z ∈ C.crossBall (w.scene i) y d,
      max (g α y) 0 ≤ e.flux.charge L i z + ε := by
  obtain ⟨d,hd,test⟩ := o.from_anchor (r := r) (a := a)
  obtain ⟨d',le,dep⟩ := w.depart hv t.valid.v t.valid.legal t.sees d hd
  let c := max c₀ d'
  have le' : d' ≤ c := le_max_right ..
  have cp : 0 < c := hd.trans_le (le.trans le')
  obtain ⟨n,ok⟩ := v.rights
  obtain ⟨m,anch,bdd,hm⟩ := ((dep y).and ((Stock.bounded_cross w y cp).and
    (eventually_ge_atTop n))).exists
  let b := g α y - ε/4
  have lab : ∀ᶠ i in U.f, b ≤ g.atD (v.label i) y :=
    ((gg.printed y).continuousAt.tendsto.comp focus).eventually
      (le_mem_nhds (by dsimp [b]; linarith))
  refine ⟨c,?_⟩
  filter_upwards [anch,t.complete,lab,s.nonneg,t.close_rep c,e.crossing y cp (ε/2) (by positivity),
    (reads m b).to_static hw (g α y - ε/2) (by unfold b; linarith)] with
    i anchor hc eq pos close price rain z hz
  let x := w.put hv (v.site i) z
  have sx : w.strings hv i x = z := w.strings_put hv hc ..
  have a₁ := w.allows_put hv hc ((ok i).mono hm) (bdd i z hz)
  have a₂ := anchor x (by rw [sx]; exact (CrossNear.symm hz).mono (Shape.Depths.const_mono le'))
  have ba : w.back hv C i x = _ := congrArg ((w.scene i).rep C) sx
  have eq' := gg.plateau c (le_max_left ..) (G.diagram (v.label i)) y _
    (CrossNear.trans hz (close z).symm).near
  have lo := rain x ⟨_,_,⟨a₁,test _ _ _ _ a₂.1,v.supports i,
    (v.scan i).trans (w.label_put hv _ z).symm,ba⟩,eq.trans eq'.symm.le⟩
  have err : |e.flux.charge L i z - s.rain i x| ≤ ε/2 := price z hz
  rw [max_le_iff]
  constructor <;> linarith [pos x,abs_le.mp err]

variable {δ : ℝ}

theorem stings [MatchAPI]
    (v : s.Alarm (w.roll r a hv C M .ord) (fun z x => h.atD z x - δ))
    {o c₀} (t : Trained r a U P w hv L)
    (hw : Tendsto β U.f (𝓝 1))
    (reads : s.Reads (w.roll r a hv C M o) g.atD)
    (sub : 0 ≤ δ)
    (steady : L.Steady c₀)
    (hh : h.Regular C.ball c₀)
    (gg : g.Regular C.ball c₀)
    (vg : ∀ d : ℝ, 0 < d → ∃ d' > 0, d' ≤ d ∧ VG l.field.K d')
    (focus : Tendsto (G.diagram ∘ v.label) U.f (𝓝 α))
    (e : s.Stock w hv L v.site) :
    e.flux.Stings U L h g α δ := by
  refine ⟨t.close_rep,e.ripple t steady,fun y _ => v.lower t hw reads gg focus e y,?_⟩
  obtain ⟨n,rep⟩ := v.repr
  obtain ⟨y,arr⟩ := Watcher.arrive_lim t fun i => (rep i).2.1
  obtain ⟨d,dp,le,dv⟩ := vg ((n:ℝ)+1)⁻¹ (by positivity)
  obtain ⟨b,c,bc,gap,lo⟩ := v.gap
  let η := (c-b)/5
  have ep : 0 < η := by unfold η; linarith
  have cash : ∀ᶠ i in U.f, β i * b ≤ b+η :=
    (hw.mul_const b).eventually (ge_mem_nhds (by linarith))
  refine ⟨y,trivial,d,dp,dv,δ+η,by linarith,?_⟩
  filter_upwards [arr,t.close_rep d,e.crossing y dp η ep,lo,cash,s.nonneg,
    focus.eventually (hh.patterned α y d dp η ep)] with i aᵢ close price lo cash pos pat
  let z := w.strings hv i (v.site i)
  have near := aᵢ.mono (Shape.Depths.const_mono le)
  have mem : e.flux.rep i z ∈ C.ball y d :=
    (near.trans (close z).symm).near
  have eq : e.flux.rep i z = v.point i := (rep i).2.2.2.2
  have price' := price z near
  rw [show w.put hv (v.site i) z = v.site i from w.put_strings hv _] at price'
  have gap' : c ≤ h ((G.diagram ∘ v.label) i) (e.flux.rep i z) - δ :=
    eq.symm ▸ (gap i)
  have diff := pat _ mem
  have et : η = (c-b)/5 := rfl
  refine ⟨z,near,?_,?_⟩ <;>
    linarith [abs_le.mp diff,abs_le.mp price',pos (v.site i)]

theorem ember [U.CI] [MatchAPI] [TuningAPI]
    {s : Skyfall r U a (r.votes a P) β H}
    (v : s.Alarm (w.roll r a hv C M .ord) (fun z x => h.atD z x - δ))
    {o c₀} (t : Trained r a U P w hv L)
    (lat : Lateral M J C)
    (hw : Tendsto β U.f (𝓝 1))
    (reads : s.Reads (w.roll r a hv C M o) g.atD)
    (sub : 0 ≤ δ)
    (steady : L.Steady c₀)
    (hh : h.Regular C.ball c₀)
    (gg : g.Regular C.ball c₀)
    (vg : ∀ d : ℝ, 0 < d → ∃ d' > 0, d' ≤ d ∧ VG l.field.K d') :
    ∃ α, ∃ e : s.Stock w hv L v.site,
      Following M.Bounded U.ultra v.label α ∧ e.flux.Stings U L h g α δ := by
  obtain ⟨n,hx⟩ := v.rights
  obtain ⟨e⟩ := s.stock t hw v.site ⟨n,Eventually.of_forall hx⟩
  obtain ⟨α,f⟩ := lat.following (U := U.ultra) v.label G n
    (Eventually.of_forall fun i => ⟨v.supports i,fun b => by
      rw [v.scan]
      exact ((hx i).tier (hv.index b)).label⟩)
  exact ⟨_,e,f,v.stings t hw reads sub steady hh gg vg f.lim e⟩

end Skyfall.Alarm
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
