module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Terrace
public import OAI.NumberTheory.RankCircuits.XL.Silk.Noeth

/-!
# Coefficient action

We organize some subgroups of `CX`, in particular the diagonal coefficient
action fixing a terrace. Invariants are detected on the nose. We prove a
finiteness property useful also later for deck groups.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

/-- Pairs with second component coming from the local Galois group. -/
def harbor (q : Primes) : Subgroup CX := (rise q).range.comap (Duo.baseHom cyclC)

lemma mem_harbor {a} : a ∈ harbor q ↔ ∃ τ, rise q τ = a.base := Iff.rfl

lemma harbor_base {a : CX} (h : a.base = 1) : a ∈ harbor q :=
  mem_harbor.mpr ⟨1,(map_one _).trans h.symm⟩

lemma harbor_isometry {a} (h : a ∈ harbor q) (c : ℂ) : v q (a.base c) = v q c := by
  obtain ⟨τ,e⟩ := mem_harbor.mp h
  rw [← e,v_rise]

namespace Terrace

variable (A : Terrace q)

def guard : Subgroup CX where
  carrier := {a | Duo.diag cyclC a.base = a ∧ ∀ c ∈ A.K, a.base c = c}
  one_mem' := ⟨map_one _,fun _ _ => rfl⟩
  mul_mem' {x y} hx hy := ⟨by rw [Duo.mul_base,map_mul,hx.1,hy.1],
    fun c h => by change x.base (y.base c) = c; rw [hy.2 c h,hx.2 c h]⟩
  inv_mem' {x} hx := ⟨by rw [Duo.inv_base,map_inv,hx.1],
    fun c h => by simpa using congrArg x.base.symm (hx.2 c h).symm⟩

lemma guard_mem {a} :
    a ∈ A.guard ↔ Duo.diag cyclC a.base = a ∧ ∀ c ∈ A.K, a.base c = c := Iff.rfl

lemma guard_rise {a} (h : a ∈ A.guard) :
    ∃ τ ∈ inertia q, rise q τ = a.base :=
  rise_onto q _ (fun c hc => h.2 c (A.snow_le hc))

lemma guard_le : A.guard ≤ harbor q := by
  intro a h
  obtain ⟨τ,_,e⟩ := A.guard_rise h
  exact mem_harbor.mpr ⟨τ,e⟩

lemma guard_integral {a} (h : a ∈ A.guard) : a.ga ∈ Set.range ig :=
  by rw [← h.1]; exact ⟨_,rfl⟩

lemma guard_base (B : Terrace q) {a} (h : a ∈ A.guard) : ∀ c ∈ B.K, a.base c ∈ B.K :=
  let ⟨_,i,e⟩ := A.guard_rise h
  e ▸ B.inert i

variable [FiberAPI]

lemma quiet {x} : Quiet A.guard x ↔ x ∈ based A.K :=
  ⟨fun h => based_iff.mpr fun _ e => h ⟨rfl,e⟩,
   fun h _ g => by rw [← g.1]; exact based_iff.mp h _ g.2⟩

lemma rolls (B : Terrace q) {R : Span X} (h : ∀ x ∈ R, x ∈ based B.K) : Rolls A.guard R := by
  obtain ⟨s,hs,es⟩ := B.small
  let := hs.fintype
  refine Rolls.of_code (c := fun a (c : s) => a.base c.val) ?_ ?_
  · refine (Set.Finite.pi' (fun c : s => finite_rise q c.val)).subset ?_
    rintro _ ⟨a,ha,rfl⟩ c
    obtain ⟨τ,i,e⟩ := A.guard_rise ha
    exact ⟨⟨τ,i⟩,congrArg (· c.val) e⟩
  intro a ha b hb e x hx
  rw [← inv_smul_eq_iff, ← mul_smul]
  have hab := A.guard.mul_mem (A.guard.inv_mem hb) ha
  refine B.quiet.mpr (h x hx) ⟨hab.1, ?_⟩
  have hk : B.K ≤
      (b⁻¹*a).base.toRingEquiv.toRingHom.eqLocusField (.id ℂ) := by
    rw [es]
    refine sup_le (fun c hc => hab.2 c (A.snow_le hc)) (Subfield.closure_le.mpr ?_)
    intro c hc
    change b.base.symm (a.base c) = c
    rw [show a.base c = b.base c from congrFun e ⟨c,hc⟩, AlgEquiv.symm_apply_apply]
  exact fun _ hc => hk hc

lemma based_some (q) (x : X) : ∃ A : Terrace q, x ∈ based A.K := by
  obtain ⟨_,hs,h⟩ := Passive.based_fg x
  obtain ⟨A,e⟩ := cofinal hs q
  exact ⟨A,based_mono e h⟩

lemma orbit (x : X) : ((fun a : CX => a • x) '' A.guard).Finite := by
  obtain ⟨B,h⟩ := based_some q x
  exact (A.rolls B (fun _ => mem_subfield.mp)).orbit (mem_subfield.mpr h)

lemma staysO (B : Terrace q) : Stays A.guard B.O := by
  intro a ha x hx
  obtain ⟨cc,hs⟩ := B.integers.mem.mp hx
  obtain ⟨c,hc,rfl⟩ := B.mem_C.mp cc
  rw [glow_const] at hs
  rw [smul_constX]
  exact B.integral (A.guard_base B ha c hc) (by rwa [harbor_isometry (A.guard_le ha)])

end Terrace

lemma Rolls.noeth {H : Subgroup CX} {R S : Span X} (r : Rolls H S)
    (stay : Stays H S) (s : Box S)
    (inv : hush H S ≤ R) (le : R ≤ S) (b : Box R) (n : Noeth R R) :
    Noeth R S := by
  obtain ⟨t,h⟩ := r.small stay s
  have := n.of_fg b (FG.hull R t.finite_toSet)
  exact this.sub (by silk) (by silk)

namespace Terrace
variable {A B : Terrace q} [FiberAPI]

omit [FiberAPI] in
lemma monoC (h : A ≤ B) : A.C ≤ B.C := by
  intro x hx
  obtain ⟨c,hc,rfl⟩ := A.mem_C.mp hx
  exact B.mem_C.mpr ⟨_,mono h hc,rfl⟩

lemma monoO (h : A ≤ B) : A.O ≤ B.O := by
  intro x hx
  obtain ⟨c,s⟩ := A.integers.mem.mp hx
  exact B.integers.mem.mpr ⟨monoC h c,s⟩

lemma finiteO (h : A ≤ B) : FG A.O B.O := by
  have rolls : Rolls A.guard B.O := by
    refine A.rolls B fun x hx => ?_
    obtain ⟨c,hc,rfl⟩ := B.mem_C.mp (B.integers.le hx)
    exact constX_mem_based.mpr hc
  have le : hush A.guard B.O ≤ A.O := by
    intro x hx
    obtain ⟨xo,quiet⟩ := mem_hush.mp hx
    obtain ⟨xc,s⟩ := B.integers.mem.mp xo
    obtain ⟨c,_,rfl⟩ := B.mem_C.mp xc
    exact A.integral (constX_mem_based.mp (A.quiet.mp quiet)) (by rwa [glow_const] at s)
  exact (rolls.noeth (A.staysO B) B.boxO le (monoO h) A.boxO A.integers.noeth).fg

/-- Descent up to a constant denominator: for any stable,
integral-constant-linear family over B, the elements with coefficients in A generate
after allowing multiplication by field constants. -/
lemma descent {S : Span X}
    (hs : ∀ x ∈ S, x ∈ based B.K) (st : Stays A.guard S) (ov : Over B.O S) :
    S ≤ B.C * hush A.guard S := by
  refine (A.rolls B hs).descent st B.boxO ov (A.staysO B) ?_ B.safeC B.integers.le
  intro a ha fixed x hx
  refine (B.quiet.mpr (hs x hx)) ⟨ha.1,?_⟩
  have f (c) (hc : c ∈ B.K) (h : v q c ≤ 1) : a.base c = c :=
    constX.injective ((smul_constX a c).symm.trans (fixed (B.integral hc h)))
  intro c hc
  by_cases h : v q c ≤ 1
  · exact f c hc h
  rw [← inv_inj,← map_inv₀]
  exact f _ (inv_mem hc) (by mist only [h])

end Terrace
end OAI.NumberTheory.RankCircuits.XL.Fiber
