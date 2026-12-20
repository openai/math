module

public import OAI.NumberTheory.ShaAV.SF.Activation.Beacon
public import OAI.NumberTheory.ShaAV.SF.Activation.Splice
public import OAI.NumberTheory.ShaAV.SF.Switches
import OAI.NumberTheory.ShaAV.SF.Activation.Filler

/- Modified from ShaFiniteness.Activation.Shift; see also credits in ShaFiniteness. -/

/-!
# From torsion approximation to shift

Use the two paths on every active branch where the event really gives a
torsion hit. Splice across the whole bar, padding the exceptions
with trivial paths; they are already allowed for in the endpoint
estimate. Inactive branches can also use trivial paths, by
`SpecsV.inactive` and the dummy provision in that estimate.
The result is a shift up to a reading-dependent correction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

variable {c w N} {J : ArchKitV d.arena} {s : SwitchV d.arena c.M}
  {T : d.script.Bop} {m : FinEmb d.K d.arena.p}
local notation "iris" => Board.Eye.iris (c.day m)
local notation "π" => permV d c.l

private def raw (s : SwitchV d.arena c.M) (t : u.Index → u.Γ) (x) :=
  -(∑ i, s.β i x • t i)

private lemma branch (spec : SpecsV w J c.l s T) (σ) (good : Prop) (f)
    (hit : good → s.CanShift m σ (c.key m σ) f) :
    ∃ X U G V g, ∃ a : c.α → u.Γ,
      Eligible d.n c.l.safe X ∧ OnPort w.pool X ∧
      CloseV w J c.l s (T σ) U ∧ At (d.script.emb m σ) U ∧
      CloseV w J c.l s X G ∧ At (d.script.emb m σ) G ∧
      TranslateV w (d.script.emb m σ) V ∧
      (Op.mask (lowRows w.probe (Jets.band d.n (scale c.q))) *
        (V * U - G * V)).DivAt d.n (d.script.emb m σ) (10 * scale c.q * u.P) ∧
      g ∈ c.l.safe ∧
      c.l.shift f * π σ = g * c.l.shift (a ∘ c.key m σ) ∧
      (good → c.EndMove w J s σ X g) := by
  have πs : π σ ∈ c.l.safe := by
    intro x
    unfold permV
    split <;> simp
  have sh (f) : c.l.shift f ∈ c.l.safe := fun x => c.l.mark_shift f x
  by_cases h : good ∧ σ ∈ d.arena.active
  · obtain ⟨t,tHit,χ,e⟩ := hit h.1 h.2
    obtain ⟨X,U,G,V,x,_,p,u₁,q,u₂,a,b⟩ := spec.bridge m σ t tHit
    refine ⟨X,U,G,V, π σ * c.l.shift (raw s t), (d.arena.action σ).symm ∘ χ,
      x.eligible, x.onPool, p,u₁,q,u₂,a,b,c.l.safe.mul_mem πs (sh _),
      ?_, fun _ => .inl ⟨t,x,rfl⟩⟩
    rw [permV, if_pos h.2]
    rw [mul_assoc, ← c.l.shift_add, c.l.perm_mul_shift]
    congr 2
    funext i
    simp only [Function.comp_apply, Pi.add_apply, map_add, AddEquiv.apply_symm_apply]
    exact e i
  · have el := spec.eligible σ
    have pool := spec.onPool σ
    have p := CloseV.refl (J := J) (S := s) el pool.triV
    have k := spec.atP σ (d.script.emb m σ)
    refine ⟨T σ,T σ,T σ,1, _, fun _ => 0, el,pool,p,k,p,k,.one,
      by simp, c.l.safe.mul_mem (sh f) πs,
      (by change _ = _ * c.l.shift 0; simp), fun g => ?_⟩
    have hn : σ ∉ d.arena.active := fun ha => h ⟨g,ha⟩
    rw [spec.inactive σ hn, permV, if_neg hn, c.l.inv_dummyGate]
    exact .inr ⟨rfl, f, rfl⟩

lemma iris_small {x y : c.Flag} (h : dist x y ≤ √(scale c.q) / u.L ^ (0.04:ℝ)) :
    dist (iris x) (iris y) ≤ c.mist := by
  refine le_of_sq_le_sq (((c.day m).dist_sq ..).trans ?_) (by money)
  change u.P * _ ≤ _
  money

namespace Primer

variable [PriceTheory] {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h
local notation "Yc" => clip Y (-C0) C0

lemma shift (fine : u.P ^ (100*A) ≤ N) (spec : SpecsV w J c.l s T)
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
end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
