module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Channel

/-!
# Pulling unilateral fees

For both slots. Compatibility with any choice of dock to the summit.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open Wall ClockData

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  (σ : Summit t Ω)

variable (P : t.D.Rig → Prop) (b : Bool)

abbrev readmit (Y : t.D.Rig) : σ.A.Rig := Y.relabel (σ.view b)

abbrev Deck (Y : t.D.Rig) (i : σ.F.I) := (σ.readmit b Y).Dock (σ.X i)

def tunnel : (t.D.A.bunker.trim P).Tunnel σ.F.bunker :=
  ⟨fun Y => σ.F.port (σ.readmit b Y.val),
   fun Y => (σ.F.dock (σ.readmit b Y.val)).transplant⟩

lemma tunnel_ok : (σ.tunnel P b).OK where
  ok Y := σ.solid.ok (σ.readmit b Y.val)
  ratio Y := ⟨1, by rw [Rat.cast_one, one_mul]; rfl,
    by rw [one_smul]; exact (σ.F.dock (σ.readmit b Y.val)).scalar⟩
  compat {i j f} hf := by
    obtain ⟨k,⟨u,hu⟩,v,hv⟩ :=
      σ.solid.policy.upper ((σ.tunnel P b).go i) ((σ.tunnel P b).go j)
    refine ⟨k,u,hu,v,hv,fun d => ?_⟩
    exact congrArg (fun τ => τ.fee d) (σ.solid.square
      (Ordnance.moves_relabel hf (σ.view b)) hu hv)

def portal := (σ.tunnel_ok P b).site σ.solid.policy

lemma dock_fee_unique {X : σ.A.Rig} {i j} (f : X.Dock (σ.X i)) (g : X.Dock (σ.X j)) (d) :
    σ.F.bunker.fee i (f.transplant.fee d) = σ.F.bunker.fee j (g.transplant.fee d) := by
  obtain ⟨k,hi,hj⟩ := σ.solid.policy.upper i j
  obtain ⟨u⟩ := (σ.F.below_iff ..).mp hi
  obtain ⟨v⟩ := (σ.F.below_iff ..).mp hj
  erw [← Bunker.fee_move (σ.F.moves u), ← Bunker.fee_move (σ.F.moves v)]
  have e := σ.solid.dock_uniq (f.post u) (g.post v)
  rw [f.transplant_post, g.transplant_post] at e
  exact congrArg (fun τ => σ.F.bunker.fee k (τ.fee d)) e

lemma portal_fee_dock (Y : (t.D.A.bunker.trim P).I) {i}
    (f : σ.Deck b Y.val i) (d) :
    (t.D.A.bunker.trim P).fee Y d ∘ σ.portal P b =
      σ.F.bunker.fee i (f.transplant.fee d) :=
  σ.dock_fee_unique (σ.F.dock (σ.readmit b Y.val)) f d

open PeakWidth

variable {P}
variable (E : (t.D.A.bunker.trim P).Estate S.clock.Pigment)
  (f g : (S.clock.Pigment → ℝ) →ₗ[ℝ] ℝ)

def channel :=
  (σ.tunnel_ok P b).channel σ.solid.policy E σ.estate (assemble S.clock.bleed 0 f g)

lemma channel_good
    (rate : 0 ≤ t.rent.k)
    (width : ∀ Y x, E.L Y x = (Y.val : t.D.Rig).farm.hrz (t.air.rows (S.clock.bleed x)))
    (band : ∀ x, E.wide x → s.band (S.clock.bleed x))
    (stock : ∀ x, E.wide x → 0 ≤ f x ∧ 0 ≤ g x) :
    (σ.channel b E f g).Good := by
  refine Bunker.Tunnel.OK.channel_good _ _ _ ?_ ?_ (fun _ => trivial)
  · intro Y x
    rw [width]
    change _ = t.air.grade _ (PeakWidth.mk _ 0 (f x) (g x))
    rw [Airspace.grade_apply, total_mk, ap_mk, zero_smul, add_zero]
    exact σ.solid.dock_pull_hrz (σ.readmit b Y.val) _
  · intro x y hx hy
    change t.rent.Wide (y + PeakWidth.mk (S.clock.bleed x) 0 (f x) (g x))
    exact PeakRent.Wide.add_flat hy rate rfl (stock x hx).1 (stock x hx).2 (.inr (band x hx))

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
