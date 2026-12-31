module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Booking
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wet

/-!
# Slot booking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

set_option autoImplicit false

open PIT Sleeve Supply Quest Cube

variable {I : Type} {M : Machine I} {s : Station I} {n : ℕ}

lemma booking_real : Post.Real (M := M) (Slot s) s :=
  fun h => swell_slot h

lemma grid_iff_pack {Y : Fin n → I → Tokens} {P : Battery M}
    {f : ∀ j, StepOp (Y j) P} {A : Vtx n → I → Tokens} {m : I → Marker}
    {x : Vtx n → Qty} {E : Battery M} {c : ℝ} :
    Grid s.U (Slot s) f A m x E c ↔ Packed s f A m x E c :=
  ⟨fun h => ⟨h.slot,h.paves,h.diamond⟩,fun h => ⟨h.slot,h.paves,h.diamond⟩⟩

lemma Placeable.reserves {m : I → Marker} (pin : Placeable s m) (v : Viewer M)
    (hs : s.Adjusted) : Post.Reserves (M := M) (Slot s) s m := by
  intro _ _ _ _ _ good fst steps white nn
  obtain ⟨_,_,r⟩ := Road.exists_of pin hs good (by
    filter_upwards [pin.valid,fst] with i p f
    exact f _ p.2) white nn
  exact ⟨_,_,⟨r.lit,r.fee,r.tends⟩, r.fits.disj, r.fits.before,
    grid_iff_pack.mpr (r.packed hs v good steps)⟩

lemma Swell.placeable {x a t m c} (h : Swell M s x a t m c) (pos : 0 < c) :
    Placeable s m := by
  have w : ∀ᶠ i in s.U.f, (m i).word ⊆ a.use i := by
    filter_upwards [h.marked.badge,h.mass.eventually (eventually_gt_nhds pos)] with i g mass
    cases isEmpty_or_nonempty (a i).idx with
    | inl h =>
      simp [weight] at mass
    | inr ne =>
      obtain ⟨j⟩ := ne
      exact (g.1 j).subset.trans (a.subset_use i j)
  refine ⟨?_, h.marked.regular.spare.mono w, h.marked.badge.mono fun _ g => g.2.2⟩
  filter_upwards [w,h.marked.allowed.valid,h.marked.badge] with i wi val g
  exact ⟨g.2.1,wi.trans val⟩

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Redemption via width and bookings. Station `s` joint, `t` axis. -/
theorem BareMint.tenderCore {t : Station I} {v : Viewer M}
    {r : Recipe s.U v.lamp Z} {wide : Qty → Prop}
    (mint : BareMint s t v r wide n)
    (up : ∀ u, t.F.Sunray u → (r.wage wide).Stride u 0) :
    let w := r.wage wide
    ∀ u, t.F.Sunray u →
      ∃ (k : ℕ) (b : Baton M), b.Stock t u ∧
      ∀ φ : Flight M k, φ.Valid t u → b.Paid t u φ.f →
        (dry t v).admits u 0 φ ∧
        ∀ m x d, w.pose x d → ∀ c : ℝ, 0 < c →
          ∀ A E, Grid s.U (Slot s) φ.f A m (rates x u) E c →
            w.Honors (φ.tour A E) (rates x u) (rates d 0) := by
  intro w u sun
  obtain ⟨b,stock,use⟩ := mint u sun
  refine ⟨n,b,stock,?_⟩
  intro φ val paid
  obtain ⟨run,redeem⟩ := use paid
  refine ⟨⟨val,Flight.Runs.endorsed run val⟩, ?_⟩
  intro m x d emit c pos A E g
  exact redeem _ _ (fun _ => Wage.Stride.repeat_pose (up u sun) emit _) pos (grid_iff_pack.mp g)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
