module

public import OAI.NumberTheory.Langlands.Preserves
public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
public import OAI.NumberTheory.Langlands.LMS.LimitAPI
public import OAI.NumberTheory.Langlands.LMS.VLimitAPI

/-!
# Interface: propagating joint tests through limits and resizes
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rack

open Filter

class LimitAPI : Prop where
  /-- Varying-category limit: pass joint tests to the limit for a finite sample space. -/
  joint_vlimit_finite {I Ω : Type} [Finite Ω] {u : Ultrafilter I}
    {C : I → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac.{0}} [Tensor D] [Rows D]
    {R : Row.Limit u C D} {S : ∀ i, LMS (C i)} {T : LMS D}
    (L : LMS.VLimit R S T) {J : JensenTest Ω} {g : ∀ i, Gens (S i) Ω}
    (hg : ∀ᶠ i in u, Joint J (S i) (g i)) :
    ∃ G, Joint J T G ∧
      ∀ ⦃a A⦄ (ha : R.Rep a A) (x : ∀ i, Ω → S i (a i)) (y : Ω → T A),
        (∀ᶠ i in u, x i ∈ g i (a i)) →
        (∀ s, (L.row ha).Rep (fun i ↦ x i s) (y s)) → y ∈ G A
  /-- Joint tests pass through resize. -/
  joint_resize {C : Ac.{0}} [Tensor C] [Rows C]
    {S T : LMS C} {p : S.Section} {c : ℝ} (f : LMS.Resize p c T)
    {Ω : Type} {J : JensenTest Ω} {g} (hg : Joint J S g) :
    Joint J T (fun A ↦ (fun x s ↦ f (x s)) '' g A)
  /-- Duplication then resize preserves tests. -/
  preserves_square {C : Ac.{0}} [Tensor C] [Rows C]
    {S T : LMS C} {p : S.Section} {c : ℝ} (f : LMS.Resize p c T)
    (he : ∀ ⦃A⦄ (x : S A), S.Centered x → T.Centered (f (S.mul x x))) :
    Preserves S T (fun A ↦ A * A) (fun x ↦ f (S.mul x x))
  /-- Limit of test-preserving centered isometries preserves tests. -/
  preserves_vlimit {I : Type} {u : Ultrafilter I}
    {B : Ac.{0}} [Tensor B] [Rows B]
    {C : I → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac.{0}} [Tensor D] [Rows D]
    {P : LMS B} {R : Row.Limit u C D} {S : ∀ i, LMS (C i)} {T : LMS D}
    (L : LMS.VLimit R S T)
    {r : ∀ i, Row B → Row (C i)} {r' : Row B → Row D}
    (hr : ∀ A, R.Rep (fun i ↦ r i A) (r' A))
    (f : ∀ i {A}, P A → S i (r i A))
    (hp : ∀ i, Preserves P (S i) (r i) (f i))
    (hd : ∀ i ⦃A⦄ (x y : P A), P.Centered x → P.Centered y →
      dist (f i x) (f i y) ≤ dist x y)
    {e : ∀ {A}, P A → T (r' A)}
    (hc : ∀ ⦃A⦄ (x : P A), P.Centered x → T.Centered (e x))
    (he : ∀ ⦃A⦄ (x : P A), P.Centered x → (L.row (hr A)).Rep (fun i ↦ f i x) (e x)) :
    Preserves P T r' e
  /-- Rebase and limit: data in a fixed system P; resize at varying anchors into systems S;
  ultralimit is T. Given a joint system in P, one gets a sound system in T. It contains
  any centered family z represented by a sequence y of generators (after resizing);
  provided distance variations of y are controlled by a fixed continuous generator x.
  (In application y is the flow of x at times tending to infinity.) -/
  sound_rebase {I Ω : Type} [TopologicalSpace Ω] {u : Ultrafilter I}
    {C : Ac.{0}} [Tensor C] [Rows C]
    {P : LMS C} {S : I → LMS C} {T : LMS C}
    (L : LMS.Limit u S T)
    {p : I → P.Section} {c : ℝ} (f : ∀ i, LMS.Resize (p i) c (S i))
    {J : JensenTest Ω} (hj : J.Regular)
    {g : Gens P Ω} (hg : Sound J P g) :
    ∃ G, Sound J T G ∧
      ∀ ⦃A⦄ (x : Ω → P A) (y : I → Ω → P A) (z : Ω → T A),
        x ∈ g A → (∀ i, y i ∈ g A) →
        (∀ i s t, dist (y i s) (y i t) ≤ dist (x s) (x t)) →
        (∀ s, (L.row A).Rep (fun i ↦ f i (y i s)) (z s)) →
        (∀ s, T.Centered (z s)) → z ∈ G A

end OAI.NumberTheory.Langlands.Rack
