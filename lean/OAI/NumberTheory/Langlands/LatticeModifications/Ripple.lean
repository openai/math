module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Dip
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Faint
public import OAI.NumberTheory.Langlands.LatticeModifications.Monument
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Temperate
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.Rise.EwerWell
import OAI.NumberTheory.Langlands.LatticeModifications.CrownRetag

/-!
# Beaming via ordinary crown wells

Draw rates on residual stations and compact palettes first; they
must not depend on the footprint, speed ratios, or crown. Then
choose one sufficiently short cap for all nearby speeds. Synchrony
transfers a claim using remarking (costing no archimedean displacement).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter KH Wall
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

namespace Ripple

def Fine (l : S.Scope p) (a : S.QuakeShape) :=
  ∀ d, Neutral l.perm (a.profile d).word

lemma single {g : Rise l Unit} {a} (e : g.y () = a) :
    ∃ n : Fine l a, g = Rise.single a n := by
  subst a
  exact ⟨g.neutral (), Rise.ext (funext fun | () => rfl)⟩

lemma bold {g : Rise l Unit} (o : g.Ordinary) {K}
    (h : Daylight.Compact p (g.y ()) K) : g.DyeRadius K where
  compact := h.1
  bold t ht i := by
    obtain ⟨h,k⟩ := h.2 t ht
    refine .ink ?_ k
    cases i
    · exact h
    · rwa [← o ()]

variable {c : Census}
open Classical

abbrev Draw (S : FieldSetup F) (c : Census) :=
  ∀ {p} {l : S.Scope p} (g : Rise l Unit), g.Ordinary → g.Jet c

variable (fc : Draw S c)

def gleam : Daylight S where
  rate {p} l {a} x K :=
    if h : Fine l a ∧ a.Ordinary then
      let g := Rise.single a h.1
      (fc g (fun _ => h.2)).rate (g.tideline x) K / 2
    else 1
  pos := by
    intros
    split
    · rename_i h
      exact half_pos ((fc (Rise.single _ h.1) (fun _ => h.2)).pos ..)
    · exact one_pos

lemma gleam_rate {a} (n : Fine l a) (o : (Rise.single a n).Ordinary)
    (x : l.RootDay a) (K) :
    (gleam fc).rate l x K =
      (fc _ o).rate ((Rise.single _ n).tideline x) K / 2 := by
  simp [gleam, n, show a.Ordinary from o ()]

variable (dim : S.clock.totalDim ≠ 0)

include dim in
lemma pays {g : Rise l Unit} (o : g.Ordinary) {d : Diadem g} {k : Crown d}
    (acc : c.accept k) {z} (fit : d.Fits z)
    {b : Basin (l.setting Unit) (g.shape g.base)}
    (val : b.Valid) (mild : b.Mild (d.A.depth/4))
    {r : ℝ} (hr : 0 < r) (wide : ∀ i j, r/2 ≤ b.w i j)
    {K} (kpa : Daylight.Compact p (g.y ()) K)
    {rate : ℝ} (bound : rate ≤ (fc _ o).rate b.y K / 2) :
    ∃ s : Site k.province, s.D = b.cap ∧
      s.R = (fun _ => b.censusRank) ∧ s.Pays K (rate * r) ∧
      ∀ x : (g.solo z).Pair, s.e (k.province.site _ x) =
        b.height (Rise.strings g.base (fun _ => x)) (Rise.label (fun _ => x)) := by
  obtain ⟨e,Z,bond,pale,std⟩ :=
    (fc _ o).sell acc ⟨_,fit⟩ val mild (half_pos hr) wide
  let s : Site k.province := ⟨b.cap,e,fun _ => b.censusRank⟩
  refine ⟨s,rfl,rfl,s.pays bond
    (b.continuous_censusRank.comp continuous_snd) (fun _ => g.censusRank_zero b dim) ?_,
    std fit⟩
  intro t ht side y hy
  exact pale (bold o kpa) t ht side y
    ⟨hy.1, hy.2.trans ((mul_le_mul_of_nonneg_right bound hr.le).trans_eq (by ring))⟩

variable {I : Type} {y : ℕ → S.QuakeShape} {j : ℕ}
  {U : UFrame I} {v : I → Venue l y} {v₀ : Venue l y}
  {f : Fleck v j} {x : l.RootDay (y j)}

section Spray
variable (n : Fine l (y j))
local notation "g" => Rise.single _ n

open Tags.String

lemma wet [HaveLocale] (o : (g).Ordinary) {d : Diadem g} {k : Crown d}
    (lim : Venue.Limit U {j} v v₀) (fit : d.Fits (fun _ => v₀.tag j))
    {H : ℝ} (pos : 0 < H)
    (light : ∀ᶠ i in U.f, ∃ t ∈ f.center i, Synch H t (Drift.radio ((g).tideline x)))
    {w} (rise : f.blot.w ≤ w)
    {q : ℚ} {cap : ℝ} (s : Site k.province) :
    let b := (g).cup x {f.blot with w} q cap
    b.Valid → b.Mild H →
    (∀ y : ((g).solo (fun _ => v₀.tag j)).Pair, s.e (k.province.site _ y) =
      b.height (Rise.strings (g).base (fun _ => y)) (Rise.label (fun _ => y))) →
    f.Soaked U k.province s.e := by
  intro b val mild h
  have sync : ∀ᶠ i in U.f, TagSynch H ((v i).tag j) (v₀.tag j) :=
    eventually_all.mpr fun a => lim j (by simp) a H
  filter_upwards [light,sync] with i li si y a ha hy
  obtain ⟨t,ht,near⟩ := li
  obtain ⟨y',eq,lab,touch⟩ := k.retag_site (z := fun _ => (v i).tag j) o fit pos si y
  obtain ⟨_,one,z⟩ := (g).cup_spray rise val mild (z := fun _ => (v i).tag j)
    y y' lab (touch false) near ha.le (hy.trans_eq ((congrArg s.e eq).trans (h y')))
  exact ⟨_,one,t,ht,z⟩

lemma light (dawn : f.FirstLight U x) {h : ℝ} (pos : 0 < h) :
    ∃ H > 0, H ≤ h ∧ ∀ᶠ i in U.f, ∃ t ∈ f.center i, Synch H t (Drift.radio ((g).tideline x)) := by
  obtain ⟨_,ps,s⟩ := dawn.near
  obtain ⟨_,pr,r⟩ := l.field.radio_wave x
  refine ⟨_,lt_min pos (lt_min ps pr),min_le_left ..,?_⟩
  filter_upwards [s] with i a
  obtain ⟨t,ht,k⟩ := a
  exact ⟨t,ht,(k.symm.mono (min_le_of_right_le (min_le_left ..))).trans
    (r.mono (min_le_of_right_le (min_le_right ..)))⟩

end Spray

include dim in
lemma gleams [HaveLocale] {D : Daylight S} (sub : D ≤ gleam fc) : D.Beaming c where
  flash {p} {l} {g} {d} {k} o acc {y} {j} eq {I} {U} {v} {v₀}
      lim fit {x} {f} dawn {r} hr lb {K} kpa := by
    obtain ⟨n,hg⟩ := single eq
    subst g
    let g := Rise.single _ n
    obtain ⟨H,pos,short,near⟩ := light n dawn (div_pos d.A.positive (by norm_num : (0:ℝ)<4))
    obtain ⟨q,hq,qlo⟩ := exists_rat_btwn (half_lt_self hr)
    obtain ⟨cap,cp,cr,small⟩ := g.cup_small x f.blot q pos
    refine ⟨cap,cp,?_⟩
    filter_upwards [small] with w mild nw rat rise
    let b := g.cup x {f.blot with w} q cap
    have val : b.Valid :=
      g.cup_valid _ (by exact_mod_cast (half_pos hr).trans hq) nw rat cp cr
    have mild' : b.Mild (d.A.depth/4) := fun i j => (mild i j).trans short
    obtain ⟨s,D',rank,pledge,rule⟩ := pays fc dim o acc fit val mild' hr
      (fun _ _ => hq.le.trans (le_max_left ..)) kpa
      ((sub l x K).trans_eq (gleam_rate fc n o x K))
    refine ⟨s,D',?_,pledge,wet n o lim fit pos near rise s val mild rule⟩
    rw [rank]
    funext _
    exact g.cup_rank dawn.reads (fun i => qlo.le.trans ((lb i).trans (rise i)))


lemma tideline (g : Rise l Unit) (x y : l.RootDay (g.y ())) (w : l.J)
    {t : ℝ} (ht : 0 < t) (h : Tags.String.Synch t (l.dayShift w x) y) :
    (g.tideline x).traj (fun _ => w) = g.tideline y := by
  funext i
  exact (l.field.station_shift w x).symm.trans (FieldOver.station_eq.mpr ⟨_, ht,h⟩)

variable [HaveLocale]

include dim

public lemma rise (f : c.Fountain) :
    ∃ D : Daylight S, D.Level ∧ ∀ d ≤ D, d.Beaming c := by
  let pick : Draw S c := fun g o => (f.smooth g o).choose
  refine ⟨gleam pick,?_,fun _ => gleams pick dim⟩
  intro p l a x y j t ht h s
  unfold gleam
  dsimp only
  split
  · rename_i ha
    let g := Rise.single a ha.1
    rw [← tideline g x y j ht h]
    exact congrArg (· / 2) ((f.smooth g (fun _ => ha.2)).choose_spec ..).symm
  · rfl

public lemma beam (f : c.Geyser) :
    ∃ D : Daylight S, D.Uniform ∧ D.Beaming c := by
  let pick : Draw S c := fun g o => (f g o).choose
  refine ⟨gleam pick,?_,gleams pick dim (fun {_} _ {_} _ _ => le_rfl)⟩
  intro p l a x y s
  unfold gleam
  dsimp only
  split
  · rename_i ha
    exact congrArg (· / 2) ((f (Rise.single _ ha.1) (fun _ => ha.2)).choose_spec ..)
  · rfl

end Ripple

public lemma Census.Fountain.beaming [HaveLocale]
    {c : Census} (fc : c.Fountain) (dim : S.clock.totalDim ≠ 0) :
    ∀ᶠ D : Daylight S in atBot, D.Beaming c := by
  obtain ⟨D, -, h⟩ := Ripple.rise dim fc
  exact (eventually_le_atBot D).mono h

end OAI.NumberTheory.Langlands.LatticeModifications
