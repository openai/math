module

import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Repose
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Tuned
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.VotesTolls
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Departure

/-!
# Raw estimates

Transport to a watcher-string lens. A plate is the swept potential
for an aligned lens, restricted to the label and offset of an
allowed pose. Its price includes the static voltage on the back
representative.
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

structure Trained (r : Station I l y) (a : Badges) (U : UFrame I) (P : Reserve)
    (w : Watcher r.v Q) (_hv : w.view.Views a.slots) (L : Lens C) : Prop where
  valid : r.Valid U a
  sees : w.view.Sees r.v0 C
  matched : w.view.Matched r.v0 r.s0 r.x P a C L.w L.V
  harbor : 0 ≤ L.b

namespace Trained

variable (t : Trained r a U P w hv L)
include t

lemma close (d : ℝ) : ∀ᶠ i in U.f, C.TagsNear (w.scene i) d :=
  (w.close hv t.valid.v t.sees d).mono fun _ h => h.symm

lemma close_rep (d : ℝ) :
    ∀ᶠ i in U.f, ∀ z, CrossNear (.const d) ((w.scene i).rep C z) z := by
  filter_upwards [t.close d] with i h z
  exact (h.symm.rep_cross z).symm


lemma sync (d : ℝ) :
    ∀ᶠ i in U.f, ∀ k : a.slots, TagSynch d (r.v0.tag k) ((r.v i).tag k) := by
  refine eventually_all.mpr fun k => ?_
  have ae : ∀ᶠ i in U.f, TagSynch d ((r.v i).tag k) (r.v0.tag k) :=
    eventually_all.mpr fun j => t.valid.v k k.2 j d
  exact ae.mono fun _ h => h.symm

lemma complete : ∀ᶠ i in U.f, ∀ k : a.slots, ((r.v i).quake k).Complete := by
  refine eventually_all.mpr fun k => ?_
  obtain ⟨c,h⟩ := FieldSetup.Scope.Quake.Open.toll (t.valid.legal k k.2).orders
  filter_upwards [t.sync (c+1)] with i hi
  exact (h.perturb (q' := (r.v i).quake k) rfl (lt_add_one c) (hi k)).complete

lemma tuned [TuningAPI] :
    ∃ P₀ > (0:ℝ), ∃ b : ℕ, 0 < b ∧ ∃ d : ℝ, ∀ᶠ i in U.f,
      Nonempty (Tuned (w.sees i) hv L.V L.w (r.votes a P) L.b P₀ b d) := by
  obtain ⟨P₀,p,b,h,d,_,g⟩ := TuningAPI.tune t.matched t.sees hv t.valid.legal
    _ (Station.votes_tolls ..) _ t.harbor
  exact ⟨_,p,_,h,_, (t.sync d).mono fun i => g (w.sees i)⟩

end Trained

namespace Watcher

variable (w) (hv)

abbrev put {i} (x : r.poses a i) (z) := (w.sees i).repose hv x z

@[simp] lemma put_strings {i} (x : r.poses a i) :
    w.put hv x (w.strings hv i x) = x :=
  (w.sees i).repose_strings hv x

@[simp] lemma label_put {i} (x : r.poses a i) (z) :
    w.label hv i (w.put hv x z) = w.label hv i x :=
  (hv.label_eq_iff ..).mpr ((w.sees i).label_repose hv x z)

lemma allows_put {i n} {x : r.poses a i} (hc : ∀ k : a.slots, ((r.v i).quake k).Complete)
    (hx : r.Allows a n i x) {z} (hz : (w.scene i).Bounded z n) :
    r.Allows a n i (w.put hv x z) :=
  ⟨(w.sees i).tier_repose hv hc x hx.tier hz, by
    simpa only [Venue.Pose.Inside, put, Viewlet.Sees.offset_repose] using hx.inside⟩

lemma bounded_strings {i n} {x : r.poses a i} (hx : r.Allows a n i x) :
    (w.scene i).Bounded (w.strings hv i x) n :=
  ((w.sees i).label_eq_bounded hv x x rfl hx.tier).mp hx.tier

lemma strings_put {i} (hc : ∀ k : a.slots, ((r.v i).quake k).Complete)
    (x : r.poses a i) (z) :
    w.strings hv i (w.put hv x z) = z :=
  (w.sees i).strings_repose hv hc x z
end Watcher

variable {ω : Arrays S a.slots} {i : I}
  {B₀ d : ℝ} {b : ℕ} {ε H P' : ℝ} {N : ℕ} {rain : r.poses a i → ℝ}

structure Plate (L : Lens C) (x : r.poses a i)
    (t : Tuned (w.sees i) hv L.V L.w ω L.b B₀ b d)
    (_f : Forecast (r.v i) a.slots rain (r.AllowsMark a N i) ω H P' ε N) : Prop where
  complete : ∀ k : a.slots, ((r.v i).quake k).Complete
  close : ∀ z, CrossNear (.const d) ((w.scene i).rep C z) z
  allows : r.Allows a N i x
  depth : b ≤ N
  budget : B₀ ≤ P'

namespace Plate

variable {x : r.poses a i} {t : Tuned (w.sees i) hv L.V L.w ω L.b B₀ b d}
    {f : Forecast (r.v i) a.slots rain (r.AllowsMark a N i) ω H P' ε N}

def sweep (_p : Plate L x t f) (z : (w.scene i).Strings) :=
  f.u t.camp (t.lift (w.put hv x z))

variable (pl : Plate L x t f)

include pl
lemma good : t.camp.Good P' N :=
  t.good.mono pl.budget pl.depth

lemma sweep_eq (z : (w.scene i).Strings) :
    pl.sweep z + L.V ((w.scene i).rep C z) =
    f.u t.camp (t.lift (w.put hv x z)) + cost ω (t.camp.volt (t.lift (w.put hv x z))) := by
  apply congrArg (pl.sweep z + ·)
  symm
  apply t.shift
  change CrossNear _ _ (w.strings hv i (w.put hv x z))
  rw [w.strings_put hv pl.complete]
  exact pl.close z

lemma estimate (z : (w.scene i).Strings) (hz : (w.scene i).Bounded z N) :
    |pl.sweep z + L.V ((w.scene i).rep C z) - rain (w.put hv x z)| ≤ ε*H := by
  rw [pl.sweep_eq]
  simpa only [t.through] using f.estimate pl.good (d := t.lift (w.put hv x z)) (by
    rw [t.through]
    exact (w.allows_put hv pl.complete pl.allows hz).mark)

lemma print_sweep : (w.scene i).Print L.w L.b pl.sweep N (ε*b) := by
  apply (w.sees i).print_repose hv pl.complete (u := fun a => f.u t.camp (t.lift a))
    x pl.allows.tier
  intro A _ _ _ _ _ _ ha y r hr hy g tier label offset path
  rw [mul_assoc]
  obtain ⟨v,good,err⟩ := t.aw f pl.budget pl.depth (Sheet.of A) (f := g)
    (fun z => Station.Allows.mark ⟨tier z, by
      simpa only [Venue.Pose.Inside, offset] using pl.allows.inside⟩)
    (fun z z' => by rw [label,label]) (fun z z' => by rw [offset,offset])
    y ⟨hy.nonneg, hr⟩ hy path
  exact ⟨v,good ha,err⟩

end Plate

lemma refine_plate [U.CI] {X : I → Type*} [∀ i, Nonempty (X i)]
    (Q : ℕ → ℝ → ∀ i, X i → Prop)
    (mono : ∀ {n m ε δ i} {x : X i}, Q m ε i x → n ≤ m → ε ≤ δ → Q n δ i x)
    (single : ∀ n ε, 0 < ε → ∀ᶠ i in U.f, ∃ x, Q n ε i x) :
    ∃ x : ∀ i, X i, ∀ n ε, 0 < ε → ∀ᶠ i in U.f, Q n ε i (x i) := by
  let e (n : ℕ) := ((n:ℝ)+1)⁻¹
  have dec : Antitone e := by intro n m h; unfold e; gcongr
  obtain ⟨x,h⟩ := U.saturation_nat (P := fun i n => Q n (e n) i) (fun n =>
    (single n (e n) (by unfold e; positivity)).mono fun _ => Exists.imp fun _ h k hk =>
      mono h hk.le (dec hk.le))
  refine ⟨x,fun n ε he => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  have hk' : e k ≤ ε := by simpa [e,one_div] using hk.le
  exact (h (max n k)).mono fun _ h => mono h (le_max_left ..)
    ((dec (le_max_right ..)).trans hk')

namespace Skyfall

variable {β : I → ℝ}

structure Stock (s : Skyfall r U a ω β H)
    (w : Watcher r.v Q) (hv : w.view.Views a.slots) (L : Lens C)
    (x : ∀ i, r.poses a i) where
  u : ∀ i, (w.scene i).Strings → ℝ
  prints (n ε) : 0 < ε → ∀ᶠ i in U.f, (w.scene i).Print L.w L.b (u i) n ε
  price (n : ℕ) (ε) : 0 < ε → ∀ᶠ i in U.f, ∀ z, (w.scene i).Bounded z n →
    |u i z + L.V ((w.scene i).rep C z) - s.rain i (w.put hv (x i) z)| ≤ ε

theorem stock [U.CI] [TuningAPI] (s : Skyfall r U a (r.votes a P) β H)
    (t : Trained r a U P w hv L) (hw : Tendsto β U.f (𝓝 1))
    (x : ∀ i, r.poses a i) (hx : ∃ n, ∀ᶠ i in U.f, r.Allows a n i (x i)) :
    Nonempty (s.Stock w hv L x) := by
  obtain ⟨B,p,b,pos,d,tune⟩ := t.tuned
  obtain ⟨N,hx⟩ := hx
  let Q n ε i v := (w.scene i).Print L.w L.b v n ε ∧
    ∀ z, (w.scene i).Bounded z n →
      |v z + L.V ((w.scene i).rep C z) - s.rain i (w.put hv (x i) z)| ≤ ε
  have single (n ε) (he : 0 < ε) : ∀ᶠ i in U.f, ∃ v, Q n ε i v := by
    let m := max n (max N b)
    have hm : n ≤ m := le_max_left ..
    have hH := s.height_pos
    let e := min (ε/b) (ε/(2*H))
    have ep : 0 < e := by unfold e; positivity
    filter_upwards [tune,hx,t.complete,t.close_rep d,
      s.forecast (thick_lim hw one_pos) p.le m e ep, hw.eventually (ge_mem_nhds one_lt_two)]
      with i ti allow hc close f bound
    obtain ⟨ti⟩ := ti
    obtain ⟨f⟩ := f
    have pl : Plate L (x i) ti f :=
      ⟨hc,close,allow.mono (by unfold m; omega),by unfold m; omega,le_rfl⟩
    refine ⟨pl.sweep, Print.weaken pl.print_sweep hm ?_, fun z hz =>
      (pl.estimate z (hz.weaken (by exact_mod_cast hm))).trans ?_⟩
    · exact (le_div_iff₀ (by positivity : 0 < (b:ℝ))).mp (min_le_left ..)
    · calc
        _ ≤ e * (2*H) := by gcongr
        _ ≤ _ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨u,h⟩ := refine_plate Q (fun h hm he =>
    ⟨Print.weaken h.1 hm he, fun z hz => (h.2 z (hz.weaken (by exact_mod_cast hm))).trans he⟩)
    single
  exact ⟨⟨u,fun n ε he => (h n ε he).mono fun _ h => h.1,
    fun n ε he => (h n ε he).mono fun _ h => h.2⟩⟩

end Skyfall
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
