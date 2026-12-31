module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook

/-!
# Masked pages

Applying a raw mask to SaleBook yields another SaleBook with the
same pages and envelope formation laws. This lets us price the
masked coupons by auction on the new book, with no need to insert
the entire (possibly huge) kernel into finite-length snapshots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter
open scoped Ac

universe u v
variable {I : Type u} {U : UFrame I} {S : Sound U}
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tau (C i)]
  {X Y : ∀ i, C i} {sites : I → Type*}
  (B : SaleBook S X sites) (f : ∀ i, Mor (X i) (Y i))

def SaleBook.mask : SaleBook S Y sites where
  mass := B.mass
  mass_pos := B.mass_pos
  mass_lb := B.mass_lb
  mass_le := B.mass_le
  item i x h := (f i).push (B.item i x h)
  item_free i x _ ht := by rw [B.item_free _ _ ht, Mor.push_bot]
  item_lower H := (B.item_lower H).mono fun i g x h t hh ht => by
    rw [← g x h t hh ht, ← Mor.seq_push, ← Mor.seq_push, tau_nat]
  item_cost H := (B.item_cost H).imp fun _ g =>
    g.mono fun _ h _ => (Length.sb_push_le (len _) ..).trans (h _)

variable [Serre.Available.{max u v}]

abbrev Sound.printPic (S : Sound U) (f : ∀ i, Mor (X i) (Y i)) : S.Pic X → S.Pic Y :=
  Snapshot.push _ (S.map f)

lemma Sound.printPic_mono (S : Sound U) : Monotone (S.printPic f) :=
  fun _ _ h => Snapshot.val_le.mp ((S.map f).push_mono h)

namespace SaleBook
variable {p : (Σ i, sites i) → ℝ} {D : Set (U.Sky sites)} {g : U.Sky sites → ℝ} {a : S.Pic X}

omit [Serre.Available] in
lemma mask_writes : (B.mask f).Writes = B.Writes := by
  unfold Writes load
  rfl

lemma mask_files : (B.mask f).book.Files p ↔ B.book.Files p := by
  change OrderSheet.CanFile _ (B.mask f).Writes p ↔ OrderSheet.CanFile _ B.Writes p
  rw [mask_writes]

lemma mask_take (w : B.book.Files p) :
    (B.mask f).book.take p = S.printPic f (B.book.take p) := by
  have m := (B.mask_files f).mpr w
  refine ((B.mask f).shows_take m).eq ((B.shows_take w).push f) ?_
  filter_upwards [B.basket_le_iff p w.pos,(B.mask f).basket_le_iff p m.pos] with i hi mi
  apply eq_of_forall_ge_iff; intro
  simp_rw [Mor.push_le_iff,mi,hi,← Mor.push_le_iff]
  rfl

variable {B} [U.CI]

lemma mask_forms (e : Soft D g) (h : B.book.surface.Forms a D g) :
    (B.mask f).book.surface.Forms (S.printPic f a) D g := by
  apply OrderSheet.forms_of_approx ((OrderSheet.covers_iff e).mpr ?_)
  · intro ε he
    obtain ⟨p,w,x,k⟩ := OrderSheet.approx e h ε he
    refine ⟨_,⟨p,(B.mask_files f).mpr w,x,rfl⟩, ?_⟩
    rw [mask_take B f w]
    exact (Snapshot.gap_push_le ..).trans_lt k
  intro p w0 x
  have w := (B.mask_files f).mp w0
  rw [mask_take B f w]
  exact S.printPic_mono _ (OrderSheet.covers_take h.covers w x)

lemma mask_rich (h : B.book.surface.Rich D) : (B.mask f).book.surface.Rich D :=
  fun _ sub _ e => Surface.forms_env ⟨_,mask_forms f e (h sub e)⟩
