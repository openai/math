module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Point

/-!
# Base extension on charts

Changing only constants, our chart rings are related by direct base
extension. The main step is eliminating the constant denominator
allowed in the descent lemma. This works because we have
a saturation property, seen easily on the vertical cuts.

What we need of this is a simple consequence for generators of the
maximal ideal at a point.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

variable [FiberAPI]

namespace Terrace

variable {A E : Terrace q}

lemma z_mono (h : A ≤ E) : A.z ∈ E.O * ⌜E.z⌝ :=
  E.integers.vanishes.mpr ⟨monoC h A.zc, A.small_z⟩

lemma residue_le (h : A ≤ E) : E.O ≤ A.O + E.O * ⌜E.z⌝ := by
  intro x hx
  obtain ⟨xc,s⟩ := E.integers.mem.mp hx
  obtain ⟨c,hc,rfl⟩ := E.mem_C.mp xc
  rw [glow_const] at s
  obtain ⟨d,hd,b,k⟩ := rem_surj q (rem q c)
  have y := A.snowO hd b
  have : constX c - constX d ∈ E.O * ⌜E.z⌝ :=
    E.integers.vanishes.mpr ⟨sub_mem xc (E.integers.le (monoO h y)),
      by rw [← map_sub,glow_const,← rem_eq_iff q s b,k]⟩
  silk

lemma C_adj (A : Terrace q) : A.C ≤ adj A.O A.z⁻¹ := by
  intro x hx
  rw [mem_adj_inv A.nz (by silk [A.boxO,A.integers.rz])]
  obtain ⟨n,s⟩ := exists_pow_lt_of_lt_one
    (show 0 < (max 1 (glow q x))⁻¹ by mist only) A.small_z
  exact ⟨n,A.integers.mem.mpr ⟨by silk [A.safeC,A.zc],by mist only [s]⟩⟩

lemma saturated (h : A ≤ E) {S T : Span X} (a : Over A.O S) (e : Over E.O T)
    (le : S ≤ T) (sat : S ⊓ (T * ⌜E.z⌝) ≤ S * ⌜A.z⌝)
    (desc : T ≤ E.C * S) : T ≤ E.O * S := by
  have b := E.boxO
  have z := E.integers.rz
  have nz := E.nz
  let R := E.O * S
  have one : R ≤ S + R * ⌜E.z⌝ := by silk [residue_le h]
  have step : R ⊓ (T * ⌜E.z⌝) ≤ R * ⌜E.z⌝ := by
    silk [Span.modular (show R * ⌜E.z⌝ ≤ T * ⌜E.z⌝ by silk) S,z_mono h]
  have adj : T ≤ Silk.adj R E.z⁻¹ := by
    dsimp only [R]
    rw [← adj_mul]
    silk [E.C_adj,le_adj S E.z⁻¹]
  intro x hx
  obtain ⟨n,k⟩ := (mem_adj_inv nz (by silk)).mp (adj hx)
  induction n with
  | zero => simpa using k
  | succ n ih =>
    rw [pow_succ',mul_assoc] at k
    have : E.z * (E.z ^ n * x) ∈ R * ⌜E.z⌝ := by silk
    exact ih (by silk [E.z⁻¹])

end Terrace

namespace Page

lemma vanishingB (A : Page q) {t : X} {x} (hx : x ∈ A.B t)
    (small : ∀ s : Sail q, s.w x < 1) :
    x ∈ A.B t * ⌜A.z⌝ := by
  obtain ⟨xf,b⟩ := A.mem_B.mp hx
  have : x / A.z ∈ A.B t := by
    refine A.mem_B.mpr ⟨by silk [A.safe,A.zf], fun w h => ?_⟩
    rcases h.1 with ⟨r,rfl⟩|⟨s,rfl⟩
    · mist only [b _ h,r.z A.toTerrace]
    · mist only [(A.tick s).bound xf (small s)]
  silk [A.nz]

variable {A E : Page q}

lemma extendB (h : A ≤ E) (m : A.M = E.M) {t} (p : BaseParam q t) :
    E.B t = E.O * A.B t := by
  have le := mono_B h t
  have a := A.boxB t
  have b := E.boxB t
  have ao : Over A.O (A.B t) := by silk [A.O_B t]
  have eo : Over E.O (E.B t) := by silk [E.O_B t]
  refine le_antisymm (Terrace.saturated h.2 ao eo le ?_ ?_) (by silk)
  · intro x hx
    obtain ⟨f,k⟩ := Span.mem_inf.mp hx
    obtain ⟨y,g,rfl⟩ := mem_mul_atom.mp k
    exact A.vanishingB f fun s => by
      mist only [(E.mem_B.mp g).2 _ (p.roof s),s.small E.toTerrace]
  have desc : E.B t ≤ E.C * hush A.guard (E.B t) :=
    Terrace.descent (fun _ g => E.coeff (E.B_le _ g))
      (fun _ u _ g => smul_B (A.guard_le u) (p.guard _ u) g
        (E.keep (A.guard_integral u) (A.guard_base _ u) (E.B_le _ g)))
      eo
  have : hush A.guard (E.B t) ≤ A.B t := by
    intro x hx
    obtain ⟨g,k⟩ := mem_hush.mp hx
    obtain ⟨f,v⟩ := E.mem_B.mp g
    exact A.mem_B.mpr ⟨A.mem_F.mpr
      ⟨by rw [m]; exact E.level f,A.quiet.mp k⟩,v⟩
  silk

lemma extend_m (h : A ≤ E) (m : A.M = E.M) (r : Seat q) :
    (E.land r).m ≤ (E.land r).R * ((A.land r).m + ⌜E.z⌝) := by
  let x := A.land r
  let y := E.land r
  obtain ⟨t,p,d⟩ := r.param
  have a := x.ring
  have b := y.ring
  have al : A.B t ≤ x.R := x.chart_le ((A.land_mem p).mpr d)
  have ab : x.R ≤ y.R := mono_land h r
  have az : A.O ≤ x.R := x.constants
  have bz : E.O ≤ y.R := y.constants
  have z := y.z
  have k : E.B t ≤ x.R + y.R * ⌜E.z⌝ := by
    silk [extendB h m p,Terrace.residue_le h.2]
  change y.m ≤ y.R * (x.m + ⌜E.z⌝)
  intro f hf
  obtain ⟨g,bg,ng,c⟩ := y.den p ((E.land_mem p).mpr d) (b.pocket.le hf)
  obtain ⟨u,ux,w,tiny,eq⟩ := Span.mem_add.mp (k c)
  silk [u⁻¹,g⁻¹]

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
