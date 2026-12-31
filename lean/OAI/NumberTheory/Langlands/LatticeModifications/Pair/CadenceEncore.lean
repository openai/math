module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Whisper
import OAI.NumberTheory.Langlands.Length.SbDist

/-! Two corollaries of the Cadence API (proved in `CadenceAPI.CadenceClosure`). -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open Cadence Filter Topology

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]

section
variable {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}
    {bank : Bank S} {g : Session x y} {χ : b.cat → ℝ}

omit [TensorMeasured S] in
lemma Powered.nonneg (pw : Powered bank x χ) (a : Ask bank x.box) : 0 ≤ a.error := by
  obtain ⟨r,_,k⟩ := pw _ (Set.countable_singleton a)
  have t := k a rfl
  have z : 0 ≤ r.score a.mask := (len _).sbDist_nonneg ..
  linarith

omit [TensorMeasured S] in
public lemma Session.Good.reserve_extra (h : g.Good) (eq : @Eq (Bank S) g.bank @bank)
    (pw : Powered bank x χ) :
    ∃ L : Set (Ask bank x.box), L.Countable ∧
      ∀ (U : UFrame ℕ), U.f ≤ atTop → ∀ P, Extra U L P → Covers g P := by
  subst bank
  have := h.right.projects.ok.finite
  choose e le bank using fun n => (h.ok n).credit
  let a (w : ℕ × t.Label) : Ask g.bank x.box := ⟨_,_,_,bank w.1 w.2⟩
  refine ⟨Set.range a, Set.countable_range _, fun _ u _ z j =>
    z (fun n => a (n,j)) (fun _ => ⟨_,rfl⟩) ?_⟩

  exact squeeze_zero (fun _ => pw.nonneg _) (fun n => le n j) (h.zero.mono_left u)

/-- One program working for countably many sessions. -/
public theorem Vocal.encore (v : Vocal x) {Q : Batteries S} (enough : Q.Enough)
    (pw : Powered bank x χ)
    {I : Type*} [Countable I]
    {c' : I → Base S} {t' : I → Format}
    {y' : ∀ i, Station (c' i) (t' i)} {g : ∀ i, Session x (y' i)}
    (eq : ∀ i, @Eq (Bank S) (g i).bank @bank) (h : ∀ i, (g i).Good) :
    ∃ p, ∀ i (U : UFrame ℕ), U.f ≤ atTop → Speaks U (g i) Q χ p := by
  choose L c cover using fun i => (h i).reserve_extra (eq i) pw
  obtain ⟨p,k⟩ := v.programs Q χ pw enough _ (Set.countable_iUnion c)
  refine ⟨p, fun i U u => ?_⟩
  obtain ⟨_,r,e⟩ := k U
  exact ⟨_,r,cover i U u _ fun a ha => e a fun n => Set.mem_iUnion.mpr ⟨i,ha n⟩⟩

end

namespace Deal
universe u v
variable [CadenceAPI] {x : Hall.{u} S} {y : Hall.{v} S}
    {M : Type} [GeneralizedBooleanAlgebra M] {bank : Bank S} {d : Deal x y M}
    {g : Booth x} {h : Booth y} {Ω : M} {π : ℕ → Finpartition Ω}
    {χ : x.cat → ℝ} {ψ : y.cat → ℝ} {Q : Batteries S}

/-- On any Fine sequence, *any pair of programs* satisfying the length criterion
actually reads the bill. Use `CadenceAPI.cadential` for existence as well. -/
public theorem Accounts.encore (a : d.Accounts bank) (hg : g.Good) (hh : h.Good)
    (f : d.Fine g h π) (enough : Q.Enough)
    (px : Powered bank g.station χ) (py : Powered bank h.station ψ)
    {U : UFrame ℕ} (u : U.f ≤ atTop)
    {p q} (i : Speaks U (d.session g h bank π) Q χ p)
    (j : Speaks U (d.session g h bank π).swap Q ψ q) :
    Tendsto (fun n => p.read q (len S) (d.pad g h (π n)).box) atTop
      (𝓝 (d.bill bank Ω χ ψ)) := by
  have qx : Quoted bank g χ := ⟨_,px.quotes⟩
  have qy : Quoted bank h ψ := ⟨_,py.quotes⟩
  have l := a.law g h hg hh
  rw [(a.account Ω).eq hg hh qx qy, ← l.value qx qy f]
  exact (CadenceAPI.cadential (l.session f)).anyLimit enough u px py i j

end Deal
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
