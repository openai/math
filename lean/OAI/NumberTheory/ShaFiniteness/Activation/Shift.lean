module

public import OAI.NumberTheory.ShaFiniteness.Activation.Beacon
public import OAI.NumberTheory.ShaFiniteness.Activation.Splice
public import OAI.NumberTheory.ShaFiniteness.Switches
import OAI.NumberTheory.ShaFiniteness.Activation.Filler

/-!
# From torsion approximation to shift

Use the two paths on every branch where the event really gives a
torsion hit. Splice across the whole bar, padding the exceptions
with trivial paths; they are already allowed for in the endpoint
estimate. The result is a shift up to a reading-dependent correction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.Scene

open OAI.NumberTheory.RankCircuits EC Jets Param Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)
variable (w : Workshop d (scale c.q)) (N : ℕ) [NeZero N]

variable {c w N} {J : ArchKit d.arena} {s : Switch d.arena c.M}
  {T : d.script.Bop} {m : FinEmb d.K d.arena.p}
local notation "iris" => Board.Eye.iris (c.day m)
local notation "π" => perm d c.l

private def raw (s : Switch d.arena c.M) (t : u.Index → u.Γ) (x) :=
  -(∑ i, s.β i x • t i)

private lemma branch (spec : Specs w J c.l s T) (σ) (good : Prop) (f)
    (hit : good → s.CanShift m σ (c.key m σ) f) :
    ∃ X U G V g, ∃ a : c.α → u.Γ,
      Eligible d.n c.l.safe X ∧ OnPort w.pool X ∧
      Close w J c.l s (T σ) U ∧ At (d.script.emb m σ) U ∧
      Close w J c.l s X G ∧ At (d.script.emb m σ) G ∧
      Translate w (d.script.emb m σ) V ∧
      (Op.mask (lowRows w.probe (Jets.band d.n (scale c.q))) *
        (V * U - G * V)).DivAt d.n (d.script.emb m σ) (10 * scale c.q * u.P) ∧
      g ∈ c.l.safe ∧
      c.l.shift f * π σ = g * c.l.shift (a ∘ c.key m σ) ∧
      (good → ∃ t, Endpoint w J c.l s σ t X ∧ g = π σ * c.l.shift (raw s t)) := by
  have πs : π σ ∈ c.l.safe := fun x => c.l.mark_perm _ x
  have sh (f) : c.l.shift f ∈ c.l.safe := fun x => c.l.mark_shift f x
  by_cases h : good
  · obtain ⟨t,tHit,χ,e⟩ := hit h
    obtain ⟨X,U,G,V,x,_,p,u₁,q,u₂,a,b⟩ := spec.bridge m σ t tHit
    refine ⟨X,U,G,V, π σ * c.l.shift (raw s t), (d.arena.action σ).symm ∘ χ,
      x.eligible, x.onPool, p,u₁,q,u₂,a,b,c.l.safe.mul_mem πs (sh _),
      ?_, fun _ => ⟨t,x,rfl⟩⟩
    unfold perm
    rw [mul_assoc, ← c.l.shift_add, c.l.perm_mul_shift]
    congr 2
    funext i
    simp only [Function.comp_apply, Pi.add_apply, map_add, AddEquiv.apply_symm_apply]
    exact e i
  · have el := spec.eligible σ
    have pool := spec.onPool σ
    have p := Close.refl (J := J) (S := s) el pool.tri
    have k := spec.atP σ (d.script.emb m σ)
    exact ⟨T σ,T σ,T σ,1, _, fun _ => 0, el,pool,p,k,p,k,.one,
      by simp, c.l.safe.mul_mem (sh f) πs,
      (by change _ = _ * c.l.shift 0; simp), fun g => (h g).elim⟩


lemma iris_small {x y : c.Flag} (h : dist x y ≤ √(scale c.q) / u.L ^ (0.04:ℝ)) :
    dist (iris x) (iris y) ≤ c.mist := by
  refine le_of_sq_le_sq (((c.day m).dist_sq ..).trans ?_) (by money)
  change u.P * _ ≤ _
  money

namespace Primer

variable [PriceTheory] {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h
local notation "Yc" => clip Y (-C0) C0

lemma shift (fine : u.P ^ (100*A) ≤ N) (spec : Specs w J c.l s T)
    {ev sh} (hit : s.Realizes ev sh c.tag) (hm : m ∈ ev) :
    ∃ g a, (∀ σ, g σ ∈ c.l.safe) ∧
      (fun _ => c.l.shift (sh m)) * π = g * c.ripple m a ∧
      dist (iris (c.printFlag N T Z)) (iris (c.P.route g Yc)) ≤ 7 * c.mist := by
  obtain ⟨F,many,can⟩ := hit.branches m hm
  choose X U G V g a el pool pu au pg ag translate transit safe gate finish
    using fun σ => branch spec σ _ _ (can σ)
  have sp : c.Splice w J s m T X :=
    ⟨V,U,G,⟨translate⟩, ⟨c.operator spec,pu,au⟩, ⟨⟨el,pool⟩,pg,ag⟩, transit⟩
  have approx := h.ends s X g F many el finish
  refine ⟨g,a,safe,funext gate,?_⟩
  refine (dist_triangle4 _ (iris (c.printFlag N X Z)) (iris (unwarp (c.P.act X) Yc)) _).trans ?_
  refine (add_le_add (add_le_add (h.splice fine sp) (iris_small ?_)) (iris_small ?_)).trans_eq
    (by ring)
  · rw [printFlag, dist_unwarp, dist_comm]
    exact h.close_work
  · money only [approx]

end Primer
end OAI.NumberTheory.ShaFiniteness.Activation.Scene
