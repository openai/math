module

public import OAI.NumberTheory.Langlands.SmRep.MackeyBasic
public import OAI.NumberTheory.Langlands.SmRep.IndPatch
import Mathlib.Tactic.Group

/-!
# Mackey restriction to a double coset

For a double coset closed in a stable open set, the corresponding quotient
of compact induction is compact induction from the intersection. In fact we
allow arbitrary continuous homomorphisms for both inducing and restricting,
and only ask a weak fiber product condition (`MackeySquare`). Closedness
gives an open orbit parametric map by Baire, allowing compact lifts as well
as testing local constancy in the parameters. Then use clopen patching to
extend from the orbit.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open Set _root_.Topology

variable {L M : Type} [Group L] [TopologicalSpace L] [Group M] [TopologicalSpace M]
variable {f : H →ₜ* G} {j : L →ₜ* G} {x : G} {i : M →ₜ* H} {k : M →ₜ* L}
variable {π : SmRep H} {U V : Set G}

namespace MackeySquare

variable (s : MackeySquare f j x i k)
include s

lemma fiber (a b : H) (y z : L) (e : f a * x * j y = f b * x * j z) :
    ∃ m, b = a * i m ∧ y = k m * z := by
  have he : f (a⁻¹ * b) * x = x * j (y * z⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv]
    calc
      _ = (f a)⁻¹ * (f b * x * j z) * (j z)⁻¹ := by group
      _ = _ := by rw [← e]; group
  obtain ⟨m,h,h'⟩ := s.onto _ _ he
  exact ⟨m, by simp [h], by simp [h']⟩

variable [IsTopologicalGroup L]

private lemma section_exists (w : (π.pull i).cind k) :
    ∃ v : G → π, ∀ h l, v (f h * x * j l) = π.ρ h ((π.pull i).evalCind k l w) := by
  have (g : G) : ∃ a, ∀ h l, g = f h * x * j l → a = π.ρ h ((π.pull i).evalCind k l w) := by
    by_cases hg : g ∈ doubleCoset f x j
    · obtain ⟨h,l,rfl⟩ := hg
      refine ⟨π.ρ h ((π.pull i).evalCind k l w), ?_⟩
      intro b z e
      obtain ⟨m,rfl,rfl⟩ := s.fiber _ _ _ _ e
      rw [evalCind_mul, pull_ρ, ρ_mul]
    · exact ⟨0,fun h l e => (hg ⟨h,l,e⟩).elim⟩
  choose v hv using this
  exact ⟨v,fun h l => hv _ h l rfl⟩

end MackeySquare

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [IsTopologicalGroup H] [IsTopologicalGroup L] [SigmaCompactSpace H] [SigmaCompactSpace L]

namespace MackeyPatch

variable (p : MackeyPatch f j U)

lemma exists_restrict [TotallyDisconnectedSpace G] (s : MackeySquare f j x i k)
    (hx : x ∈ U) (hc : IsLocallyClosed (doubleCoset f x j))
    (w : (π.pull i).cind k) :
    ∃ v : p.rep π,
      ∀ l, π.evalCind f (x * j l) v.val = (π.pull i).evalCind k l w := by
  obtain ⟨u,e⟩ := s.section_exists w
  have he : ∀ h, ∀ g ∈ doubleCoset f x j, u (f h * g) = π.ρ h (u g) := by
    rintro h _ ⟨a,l,rfl⟩
    rw [e, ← mul_assoc, ← mul_assoc, ← map_mul, e, ρ_mul]
  have hl : ∀ g ∈ doubleCoset f x j, ∀ᶠ y in 𝓝[doubleCoset f x j] g, u y = u g := by
    intro g hg
    rw [nhdsWithin_eq_map_subtype_coe hg, eventually_map]
    obtain ⟨a,l,rfl⟩ := mem_doubleCoset.mp hg
    refine Eventually.filter_mono ((orbitParam_isOpenMap hc).nhds_le (a,l)) ?_
    rw [eventually_map]
    filter_upwards [
      (continuous_fst.tendsto (a,l)).eventually
        ((π.locallyConstant_ρ ((π.pull i).evalCind k l w)).eventually_eq a),
      (continuous_snd.tendsto (a,l)).eventually
        (((π.pull i).locallyConstant_cind k w).eventually_eq l)] with z hz hz'
    change u (f z.1 * x * j z.2) = _
    rw [e,e,hz']
    exact hz
  have ho (l : L) : x * j l ∈ doubleCoset f x j :=
    doubleCoset_right (mem_doubleCoset_self ..) l
  refine (extend_cind (fun h _ => doubleCoset_left h) p.left p.isOpen u he hl ?_).elim
    (fun v hv => ⟨⟨v,hv.2⟩, fun l => (hv.1 _ (ho l)).trans (by simpa using e 1 l)⟩)
  obtain ⟨C,hC,hw⟩ := (π.pull i).compact_cind k w
  refine ⟨(fun l => x * j l) '' C, ?_, hC.image (by fun_prop), ?_⟩
  · rintro _ ⟨l,_,rfl⟩
    exact ⟨ho l,p.right l _ hx⟩
  · rintro _ ⟨a,l,rfl⟩ hg
    obtain ⟨m,y,hy,rfl⟩ := hw l (fun eh => hg (by rw [e,eh,map_zero]))
    exact ⟨a * i m, x * j y, ⟨y,hy,rfl⟩, by
      rw [map_mul, map_mul, mul_assoc _ (f (i m)), ← mul_assoc (f (i m)), s.comm]
      simp only [mul_assoc]⟩

variable [LocallyCompactSpace H] [LocallyCompactSpace L]

lemma restrict_compact (s : MackeySquare f j x i k) (hx : x ∈ U)
    (ho : IsOpen (U \ doubleCoset f x j)) (v : p.rep π) :
    BoundedMod k {l | π.evalCind f (x * j l) v.val ≠ 0} := by
  obtain ⟨C,hC,hCc,hv⟩ := π.compact_cind_subset f v.val
  have hit : C ∩ (U \ doubleCoset f x j)ᶜ ⊆ doubleCoset f x j := by
    rintro g ⟨hg,hn⟩
    have gu : g ∈ U := by
      by_contra hh
      exact hC hg (v.property g hh)
    by_contra hh
    exact hn ⟨gu,hh⟩
  obtain ⟨D,hD,hd⟩ := doubleCoset_compact (p.orbit_locallyClosed hx ho)
    (hCc.inter_right ho.isClosed_compl) hit
  refine ⟨D,hD,?_⟩
  intro l hl
  obtain ⟨h,y,hy,e⟩ := hv _ hl
  have hy' : y ∈ doubleCoset f x j := by
    have : x * j l ∈ doubleCoset f x j :=
      doubleCoset_right (mem_doubleCoset_self ..) l
    rw [e] at this
    simpa using doubleCoset_left h⁻¹ this
  obtain ⟨a,z,hz,rfl⟩ := hd y ⟨hy,fun hn => hn.2 hy'⟩
  obtain ⟨m,_,el⟩ := s.fiber 1 (h * a) l z (by simpa [mul_assoc] using e)
  exact ⟨m,z,hz,el⟩

variable (s : MackeySquare f j x i k) (hx : x ∈ U)
  (ho : IsOpen (U \ doubleCoset f x j))

/-- Restriction to the double coset. -/
def proj (π : SmRep H) : (p.rep π).Hom ((π.pull i).cind k) where
  toFun v := (π.pull i).mkCind k
    (fun l => π.evalCind f (x * j l) v.val)
    (by
      intro m l
      rw [map_mul, ← mul_assoc, ← s.comm, mul_assoc, evalCind_mul, pull_ρ])
    (((p.rep π).smooth v).mono fun a ha l => by
      rw [map_mul, ← mul_assoc, ← evalCind_ρ]
      exact congrArg (fun w : p.rep π => π.evalCind f (x * j l) w.val) ha)
    (p.restrict_compact s hx ho v)
  map_add' _ _ := (π.pull i).ext_cind k fun l => map_add (π.evalCind f _) _ _
  map_smul' _ _ := (π.pull i).ext_cind k fun l => map_smul (π.evalCind f _) _ _
  comm' a v := (π.pull i).ext_cind k fun l => by
    change π.evalCind _ _ ((π.cind f).ρ (j a) v.val) =
      π.evalCind _ (x * j (l * a)) v.val
    rw [evalCind_ρ, map_mul, mul_assoc]

lemma eval_proj (v : p.rep π) (l : L) :
    (π.pull i).evalCind k l (p.proj s hx ho π v) =
      π.evalCind f (x * j l) (p.incl π v) := rfl

variable [TotallyDisconnectedSpace G]

lemma surjective_proj (π : SmRep H) : Function.Surjective (p.proj s hx ho π) := by
  intro w
  obtain ⟨v,e⟩ := p.exists_restrict s hx (p.orbit_locallyClosed hx ho) w
  exact ⟨v,(π.pull i).ext_cind k e⟩

lemma ses (π : SmRep H) :
    SES ((p.diff ho).inclusion p sdiff_subset π) (p.proj s hx ho π) where
  injective _ _ h := Subtype.ext (congrArg (fun v : p.rep π => v.val) h)
  exact v := by
    constructor
    · intro hv
      refine ⟨⟨v.val, ?_⟩,rfl⟩
      intro g hg
      by_cases gu : g ∈ U
      · have : g ∈ doubleCoset f x j := by
          by_contra hn
          exact hg ⟨gu,hn⟩
        obtain ⟨a,l,rfl⟩ := this
        have hz : π.evalCind f (x * j l) v.val = 0 :=
          (p.eval_proj s hx ho v l).symm.trans (by rw [hv,map_zero])
        rw [mul_assoc, evalCind_mul, hz, map_zero]
      · exact v.property g gu
    · rintro ⟨w,rfl⟩
      refine (π.pull i).ext_cind k fun l => ?_
      rw [eval_proj, map_zero]
      exact w.property _ fun h => h.2 (doubleCoset_right (mem_doubleCoset_self ..) l)
  surjective := p.surjective_proj s hx ho π

include s hx in
lemma exists_ses (q : MackeyPatch f j V) (h : V = U \ doubleCoset f x j)
    (π : SmRep H) :
    ∃ a : (q.rep π).Hom (p.rep π), ∃ b : (p.rep π).Hom ((π.pull i).cind k), SES a b := by
  subst V
  exact ⟨_,_,p.ses s hx q.isOpen π⟩

end MackeyPatch

namespace MackeySquare

variable [LocallyCompactSpace H] [LocallyCompactSpace L] [TotallyDisconnectedSpace G]
variable (s : MackeySquare f j x i k)

/-- Mackey base change in a single double coset. -/
def baseChange (hall : doubleCoset f x j = univ) (π : SmRep H) :
    ((π.cind f).pull j).Iso ((π.pull i).cind k) :=
  let p := MackeyPatch.univ f j
  have ho : IsOpen (univ \ doubleCoset f x j) := by simp [hall]
  (p.repUniv rfl π).symm.trans ((p.proj s (mem_univ x) ho π).ofBijective (by
    have h := p.ses s (mem_univ x) ho π
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,h.surjective⟩
    intro v hv
    obtain ⟨w,rfl⟩ := (h.exact v).mp hv
    rw [((p.diff ho).rep_empty (by simp [hall]) π).elim w 0, map_zero]))

lemma eval_baseChange (hall : doubleCoset f x j = univ) (v : π.cind f) (l : L) :
    (π.pull i).evalCind k l (s.baseChange hall π v) = π.evalCind f (x * j l) v :=
  congrArg (π.evalCind f (x * j l)) ((MackeyPatch.univ f j).incl_repUniv_symm rfl v)

end MackeySquare

end OAI.NumberTheory.Langlands.SmRep
