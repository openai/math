module
public import OAI.NumberTheory.RankCircuits.XL.DL.Wind
public import OAI.NumberTheory.RankCircuits.XL.DL.Scores
public import OAI.NumberTheory.RankCircuits.XL.Auto.CofreeAPI

/-!
# Typhoon: changing tame labels on symbols
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber Gal


namespace Harp

variable {p : Primes} (b : Bay p)
variable (A : Harp)

private theorem normalizes : A.openL.Normalizes A.L := by
  intro q
  unfold openL
  split
  next h =>
    rw [A.principal _ h,@Subgroup.normalizer_eq_top _ _ _ (pool_normal _)]
  next => exact Subgroup.le_normalizer

theorem split [Current] [Cofree] (d : p ∉ A.slots) (h : Calm p A.L) :
    SplitDeck A.kernel (A.deck ℤ_[p] b.H) := by
  have laws := Cofree.laws
    (p.prop.odd_of_ne_two (Nat.ne_of_gt b.anchor.three_le)) b.flow.diagnostic
  have k := A.calm_openL h d
  obtain ⟨_,_,g,r⟩ := k.good.reps h.good
  obtain ⟨f,mem,e⟩ := laws.reynolds ⟨k.good,k.central,k.neat⟩ ⟨h.good,h.central,h.neat⟩
    A.le_openL A.normalizes r
  refine splitDeck_of_reynolds (b.flow.spills h).injective
    (A.deck_kernel _ _) (fun i => ⟨g i,r.mem i⟩) (fun j => ?_)
    (f.restrict (fun x _ => mem x)) (fun x => ?_)
  · obtain ⟨π,hπ⟩ := r.exists_equiv (r.left j.prop)
    refine ⟨π.symm,fun i => ?_⟩
    change (g (π.symm i))⁻¹ * (j.val * g i) ∈ A.L.ka
    simpa only [π.apply_symm_apply] using hπ (π.symm i)
  · apply Subtype.ext
    simp only [Submodule.coe_sum,val_deck,LinearMap.coe_restrict_apply,
      InvMemClass.coe_inv,map_inv]
    exact e _ x.prop

theorem live [Sea] [Current] [Cofree]
    (d : p ∉ A.slots) (h : Calm p A.L)
    (ns : ∀ q ∈ A.slots, ¬ b.anchor.bar.ScalarI q) :
    A.Live p b.H := by
  refine ⟨d,A.pure_of (fun q x hx => ?_),b.flow.spills h,
    fun y _ => b.flow.floats y,A.split b d h⟩
  have away := ne_of_mem_of_not_mem q.prop d
  have k := calm_evenPool h away
  refine (b.post_pier k.good).vanish (b.flow.spills k) (fun V occ => ns _ q.prop ?_) hx
  obtain ⟨y,hy,n,e⟩ := Bay.hears_iff.mp occ
  have s : Stable q (evenPool q) y := by simpa using hy q
  obtain ⟨C,hC⟩ := extract n e (stableSpace _ _ q (evenPool q)) s
    (fun g _ m => Stable.smul m g)
  exact C.scalar (snow b away)
    (fun v => Stable.mono (hC v).1 (fun _ => det_one_evenPool))


variable {b}

/-- The spectral component on tides at the level. -/
abbrev stageSea (V : b.packets) : Submodule (QL p) b.sea :=
  A.space (QL p) b.sea ⊓ b.deck V

theorem concert [Inertia] (d : p ∉ A.slots)
    {S : A.StringsAll} (keys : ∀ q, Keyed p b.H (S q)) (V : b.packets) :
    A.Plays S (A.stageSea V) (fun q => inertiaTone V q) where
  over _ hx := Bay.pier_over.mpr hx.1
  principal q := ⟨fun _ hx => (A.stage _ _ q).poolFix hx.1,
    fun k _ hx => ⟨(A.stage _ _ q).here k hx.1,Bay.Eigen.ga hx.2 _⟩⟩
  accord q := by
    have away := ne_of_mem_of_not_mem q.prop d
    obtain ⟨_,r,t⟩ := tone_root V away
    exact (keys q).accord _ r t (fun _ hx => tone_trace away hx.2)

theorem post_score (h : A.L.Good) (S : A.StringsAll) (t : A.slots → ℤ_[p]) :
    b.Post (A.score b.H S t) :=
  ⟨⟨_,h,A.chord_le _⟩,fun g _ => A.chord_map _ (b.tr_ga g)⟩


variable {A}

private theorem cubic [Current] {D : Submodule ℤ_[p] b.H}
    (post : b.Post D) (sp : Spills D) (k : GQ)
    (test : ∀ W : b.packets, W.tr k ^ 3 = p.val * W.tr k) :
    ∀ x ∈ D, b.tr k (b.tr k (b.tr k x)) = p.val • b.tr k x := by
  refine fun x hx => post.detect sp
    (fun x => b.tr k (b.tr k (b.tr k x)) = p.val • b.tr k x)
    (by simp) (fun x y u v => by rw [map_add,map_add,map_add,u,v,smul_add])
    (fun W y _ _ e => ?_) hx
  have h : b.lap k (b.lap k (b.lap k y)) = p.val • b.lap k y := by
    rw [e,map_smul,e,smul_smul,map_smul,e,smul_smul,mul_assoc,← pow_three, test, mul_smul,
      Nat.cast_smul_eq_nsmul]
  exact DFunLike.congr_fun h 1


private theorem quadratic [Current] {D : Submodule ℤ_[p] b.H}
    (post : b.Post D) (sp : Spills D) (k : GQ) :
    (∀ x ∈ D, b.tr k (b.tr k x) = p.val • x) ↔
      ∀ W, b.Occurs D W → W.tr k ^ 2 = p.val := by
  constructor
  · rintro h W ⟨y,hy,n,e⟩
    have t : b.lap k (b.lap k y) = p.val • y :=
      Wave.ext fun z => h _ (hy z)
    rw [e,map_smul,e,smul_smul,← pow_two] at t
    apply smul_left_injective _ n
    dsimp only
    rwa [Nat.cast_smul_eq_nsmul]
  · refine fun test x hx => post.detect sp
      (fun x => b.tr k (b.tr k x) = p.val • x)
      (by simp) (fun x y u v => by rw [map_add,map_add,u,v,smul_add])
      (fun W y hy n e => ?_) hx
    have h : b.lap k (b.lap k y) = p.val • y := by
      rw [e,map_smul,e,smul_smul,← pow_two,test W ⟨y,hy,n,e⟩,Nat.cast_smul_eq_nsmul]
    exact DFunLike.congr_fun h 1

/-- A packet in one score with zero test implies one in the other score,
even when the test slot presents a ramified quadratic ambiguity. -/
theorem echoes [Current] (h : A.Live p b.H) (good : A.L.Good)
    {S : A.StringsAll} {t u : A.slots → ℤ_[p]} (ht : A.Heard S t) (hu : A.Heard S u)
    (con : ∀ q, (p.val : ℤ_[p]) ∣ t q - u q)
    (k : GQ) (test : ∀ W : b.packets, W.tr k = 0 ∨ W.tr k ^ 2 = p.val)
    {V : b.packets} (o : b.Occurs (A.score b.H S t) V) (zero : V.tr k = 0) :
    ∃ W, b.Occurs (A.score b.H S u) W ∧ W.tr k = 0 := by
  by_contra! ex
  have cub := cubic (A.post_score good S t) (h.carries ht) k fun W => by
    rcases test W with e|e
    · simp [e]
    · rw [← e]
      exact pow_succ _ 2
  have quad := (quadratic (A.post_score good S u) (h.carries hu) k).mpr
    fun W w => (test W).resolve_left (ex W w)
  have back := (quadratic (A.post_score good S t) (h.carries ht) k).mp
    (h.modulates ht hu con _ (b.tr_ga k) cub quad) _ o
  rw [zero,zero_pow (by decide)] at back
  exact (NeZero.ne _) back.symm

private theorem pair {q : Primes} (S : Strings q)
    (hp : p.val = 3) {x y : QL p} (i : IsInk x) (r : S.Realized x)
    (change : x = y ∨ (x = -1 ∧ y = 2)) :
    ∃ t u : ℤ_[p], x = ink p t ∧ y = ink p u ∧ S.Realized (ink p u) ∧
      (p.val : ℤ_[p]) ∣ t - u := by
  rcases change with rfl | ⟨rfl,rfl⟩
  · obtain ⟨t,rfl⟩ := i
    exact ⟨t,t,rfl,rfl,r,by simp⟩
  · refine ⟨-1,2,by simp,by rw [map_ofNat],?_,?_⟩
    · rw [map_ofNat]
      exact S.realized_two
    · have g := congrArg (Nat.cast (R := ℤ_[p])) hp
      rw [g,Nat.cast_ofNat]
      exact ⟨-1, by ring⟩

variable (A)

/-- Move between congruent scores and read off the target tones. -/
theorem move [Sea] [Current] [Cofree] [Inertia]
    {f : Primes → QL p} {k : GQ} {V : b.packets}
    (h : Typhoon A.slots A.L f k V) (o : b.Hears A.L V) :
    ∃ W, b.Hears A.L W ∧ After A.slots f k W := by
  have d : p ∉ A.slots := fun m => h.away p m rfl
  have live := A.live b d h.calm h.nonscalar
  choose S keys using fun q : A.slots => keyed b (h.away _ q.prop)
  have plays := A.concert d keys V
  obtain ⟨x,hx,n,e⟩ := Bay.hears_iff.mp o
  have m : x ∈ A.stageSea V := ⟨hx,e⟩
  have r := plays.realizes live m n
  choose t u et eu hu con using fun q : A.slots =>
    pair (S q) h.three (h.ink _ q.prop) (r q) (h.change _ q.prop)
  obtain ⟨z,hz,nz,score⟩ := plays.sounds live et m n
  have ht : A.Heard S t := fun q => (et q) ▸ (r q)
  obtain ⟨W,⟨y,hy,ny,a⟩,zero⟩ := echoes live h.calm.good ht hu con k
    (fun W => by
      rw [congrArg (Nat.cast (R := QL p)) h.three,Nat.cast_ofNat]
      exact h.test W) ⟨z,score,nz,hz.2⟩ h.zero
  have l := Wave.over_mono (A.chord_le _) hy
  refine ⟨W,⟨y,l,ny,a⟩,fun q hq => ?_,zero⟩
  rw [show f q = _ from eu ⟨q,hq⟩]
  exact (A.concert d keys W).read_score hu ⟨Bay.pier_over.mp l,a⟩ ny hy ⟨q,hq⟩

end Harp


theorem typhoonLaw [Sea] [Current] [Cofree] [Inertia] : TyphoonLaw where
  crosswind := crosswind
  typhoon t h := Harp.move ⟨_,_,t.pool⟩ t h

end OAI.NumberTheory.RankCircuits.XL.DL
