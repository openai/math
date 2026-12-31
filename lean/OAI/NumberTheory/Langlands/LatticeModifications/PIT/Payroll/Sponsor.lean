module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Mass

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {i : I} {J : I → Type} {m : I → Marker}


/-- Coordinate play against all compatible endpoint words. -/
def Audible {a b : Batch M.N} (g : Tape M a b) {Y} {E : Battery M} (f : Op Y E)
    (i : I) (j : (a i).idx) (k : (b i).idx) :=
  (M.bench i).rank (E i) = 1 ∧
    ∀ A B, deg A = ((a i).term j).g → deg B = ((b i).term k).g →
      ∃ X, PlaysEdge g f i X A B j k

def Sponsor (s : Station I) (x : Qty) {a b : Batch M.N} (g : Tape M a b) (P Q : Plate p)
    (d : Placing a J) (e : Placing b J) :=
  ∀ u : Pick s.U J, ∃ (Y : I → Tokens) (E : Battery M) (f : Op Y E),
    SignedPay s s.Open x P Q f ∧
      ∀ᶠ i in s.U.f, ∀ h, Audible g f i (d i (u.at h)) (e i (u.at h))

theorem sponsored [∀ i, Fintype (J i)] {a b : Sheet M.N D} {g : Tape M a.box b.box}
    {d : Placing a.box J} {e : Placing b.box J} {P Q : Plate p} {R T}
    (adj : s.Adjusted) (law : Annual p) (light : ∀ i, (p i).Full)
    (stripe : ∀ᶠ i in s.U.f, Stripe g (d i) (e i)) (ha : Marked s m a) (hb : Marked s m b)
    (w : s.F.White a.tag.width) (source : Sponsor s a.tag.width g P Q d e)
    (hR : Receipts.Valid s.U R) (hT : Receipts.Valid s.U T) :
    Subtle s p (fun i => (g.map p i).push (P.claim R i)) (Q.claim T) := by
  refine weigh ha d (fun i j => OfferEdge g P Q R T i (d i j) (e i j))
    (stripe.mono fun i hi _ _ => law.edge (light i) hi) ?_
  intro u
  obtain ⟨Y,E,f,fee,h⟩ := source u
  obtain ⟨A,r,a1,a2,a3⟩ := held_slot adj ha R d u
  obtain ⟨B,t,b1,b2,b3⟩ := held_slot adj hb T e u
  refine ⟨_,tiny_seam fee (a1.mark w) a1.ok b1.peg (a2 hR) (b2 hT) ?_,?_⟩
  · filter_upwards [u.live,h,a3,b3] with i hi H K L
    obtain ⟨X,y,z,n,_⟩ := (H hi).2 _ _ (K hi).degree (L hi).degree
    exact n

  · filter_upwards [h,a3,b3] with i H K L hi
    obtain ⟨X,y,z,b⟩ := (H hi).2 _ _ (K hi).degree (L hi).degree
    exact ⟨Y,E,f,X,A i,B i,⟨y,z,b⟩,post_worth d (H hi).1 y,
      by rw [(K hi).slip,(L hi).slip]⟩

variable {n : ℕ}

def Choir {a : Vtx n → Batch M.N} (g : Tapes a)
    {Y : Fin n → I → Tokens} {E : Battery M} (f : ∀ k, Op (Y k) E)
    (i : I) (j : ∀ v, (a v i).idx) :=
  (M.bench i).rank (E i) = 1 ∧
    ∀ A, (∀ v, deg (A v) = ((a v i).term (j v)).g) →
      ∃ X, PlaysBox g f i X A j

def SponsorBox (s : Station I) (x : Qty) {a : Vtx n → Batch M.N} (g : Tapes a)
    (P Q : Vtx n → Plate p) (d : ∀ v, Placing (a v) J) (need : Vtx n → Prop) (k : ℕ) :=
  ∀ u : Pick s.U J, ∃ (Y : Fin n → I → Tokens) (E : Battery M) (f : ∀ c, Op (Y c) E),
    Checks s x P Q f need k ∧
      ∀ᶠ i in s.U.f, ∀ h, Choir g f i (fun v => d v i (u.at h))

theorem sponsored_box [∀ i, Fintype (J i)] {a : Vtx n → Sheet M.N D}
    {g : Tapes (fun v => (a v).box)}
    {d : ∀ v, Placing (a v).box J} {P Q : Vtx n → Plate p} {need k}
    {R : ∀ v, Receipts M (a v).box}
    (adj : s.Adjusted) (law : Annual p) (light : ∀ i, (p i).Full)
    (stripe : ∀ᶠ i in s.U.f, ∀ v t e, Stripe (g v t e) (d v i) (d t i))
    (ha : ∀ v, Marked s m (a v))
    (source : SponsorBox s (a ⊥).tag.width g P Q d need k)
    (hR : ∀ v, need v → Receipts.Valid s.U (R v)) :
    Thin s p (boxFee g P Q R k) := by
  refine weigh (ha ⊥) (d ⊥) (fun i j => OfferBox g P Q R k i (fun v => d v i j))
    (stripe.mono fun i hi _ _ => law.cube (light i) hi) ?_
  intro u
  obtain ⟨Y,E,f,fee,h⟩ := source u
  choose A r q t z using fun v => held_slot adj (ha v) (R v) (d v) u
  refine ⟨_, tiny_tooth (r := fun i v => r v i) need (q ⊥).peg (q ⊤).peg
    (fun v n => t v (hR v n)) ?_ k (fun e => fee _ _ (q ⊥) e _), ?_⟩
  · filter_upwards [u.live,h,eventually_all.mpr z] with i hi H K v t e
    obtain ⟨X,y,b⟩ := (H hi).2 _ (fun v => (K v hi).degree)
    exact (b _ _ e).choose

  · filter_upwards [h,eventually_all.mpr z] with i H K hi
    obtain ⟨X,y,b⟩ := (H hi).2 _ (fun v => (K v hi).degree)
    exact ⟨Y,E,f,X,_,⟨y,b⟩,post_worth (d ⊥) (H hi).1 (y ⊥),
      by rw [funext (fun v => (K v hi).slip)]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
