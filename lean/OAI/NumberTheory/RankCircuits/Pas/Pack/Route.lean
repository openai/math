/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Sort

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.View g} {X : C.Obj}
variable {z : g.R} {S : Obj.{0}} [HIdx S]

def Parcel (z : g.R) (b : Board S V.carrier) (p : V.Pt) (f : S → V.Pt) : Prop :=
  ∃ P : (S ⟶ᵢ S) → V.Pt, Packed z b P ∧ p = P (iid S) ∧ f = fun i => P (iconst S i)

def Route (b : Board S X) (u : X.Aut) (s : S → X.Aut) : Prop :=
  ∃ R : (S ⟶ᵢ S) → X.Aut, Legal R ∧
    (∀ ⦃d e P⦄, zHt P = 0 → Fits P d e →
      SemiconjBy (b.seat P) (R d).hom (R e).hom) ∧
    u = R (iid S) ∧ s = fun i => R (iconst S i)

namespace Route

omit [HIdx S]
variable {b : Board S X} {u v : X.Aut} {s t : S → X.Aut}

lemma inv (h : Route b u s) : Route b u⁻¹ (fun i => (s i)⁻¹) := by
  obtain ⟨R,l,h,rfl,rfl⟩ := h
  exact ⟨fun d => (R d)⁻¹, by legal, fun _ _ _ a b => Board.semi_hom_inv (h a b), rfl,rfl⟩

lemma mul (h : Route b u s) (k : Route b v t) :
    Route b (u*v) (fun i => s i * t i) := by
  obtain ⟨R,l,h,rfl,rfl⟩ := h
  obtain ⟨P,m,k,rfl,rfl⟩ := k
  exact ⟨fun d => R d * P d, by legal,
    fun _ _ _ a b => (h a b).mul_right (k a b), rfl,rfl⟩

end Route

variable {b : Board S V.carrier} {p q : V.Pt} {s t : S → V.Pt}

lemma Wrapped.parcel (h : Wrapped z b p) : Parcel z b p (fun _ => p) :=
  ⟨_, h.repeat, rfl,rfl⟩

namespace Parcel

variable (h : Parcel z b p s)
include h

lemma reg : Legal s := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  have lr : Legal R := r.reg; legal

lemma act {u} {v} (k : Route b u v) :
    Parcel z b (V.act u p) (fun i => V.act (v i) (s i)) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  obtain ⟨M,l,k,rfl,rfl⟩ := k
  exact ⟨_, r.act l k, rfl,rfl⟩

lemma add (k : Parcel z b q t) :
    Parcel z b (p + q) (fun i => s i + t i) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  obtain ⟨M,m,rfl,rfl⟩ := k
  exact ⟨_, r.add m, rfl,rfl⟩

lemma sup (k : Parcel z b q t) :
    Parcel z b (p ⊔ q) (fun i => s i ⊔ t i) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  obtain ⟨M,m,rfl,rfl⟩ := k
  exact ⟨_, r.sup m, rfl,rfl⟩

lemma inf (k : Parcel z b q t) :
    Parcel z b (p ⊓ q) (fun i => s i ⊓ t i) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  obtain ⟨M,m,rfl,rfl⟩ := k
  exact ⟨_, r.inf m, rfl,rfl⟩

variable [Nonempty S] [Testable S]

lemma tr :
    p.tr =ₐ[z] rexpect (HDist.unif S) (fun i => (s i).tr) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  simpa only [iid_apply] using r.tr (iid S)

lemma norm_sq :
    p.norm ^ 2 =ₐ[z] rexpect (HDist.unif S) (fun i => (s i).norm ^ 2) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  simpa only [iid_apply] using r.norm_sq (iid S)

lemma owe (k : Parcel z b q t) {a : g.R} (ha : a ≼ₐ[z] 1) :
    p.owe q a =ₐ[z] rexpect (HDist.unif S) (fun i => (s i).owe (t i) a) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  obtain ⟨M,m,rfl,rfl⟩ := k
  simpa only [iid_apply] using r.owe m ha (iid S)

lemma tail_sq (k : Parcel z b q t) {a : g.R} (ha : a ≼ₐ[z] 1) :
    p.tail q a ^ 2 =ₐ[z] rexpect (HDist.unif S) (fun i => (s i).tail (t i) a ^ 2) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  obtain ⟨M,m,rfl,rfl⟩ := k
  simpa only [iid_apply] using r.tail_sq m ha (iid S)

lemma d₁ (k : Parcel z b q t) :
    p.d₁ q =ₐ[z] rexpect (HDist.unif S) (fun i => (s i).d₁ (t i)) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  obtain ⟨M,m,rfl,rfl⟩ := k
  simpa only [iid_apply] using r.d₁ m (iid S)

lemma d_sq (k : Parcel z b q t) :
    p.d q ^ 2 =ₐ[z] rexpect (HDist.unif S) (fun i => (s i).d (t i) ^ 2) := by
  obtain ⟨R,r,rfl,rfl⟩ := h
  obtain ⟨M,m,rfl,rfl⟩ := k
  simpa only [iid_apply] using r.d_sq m (iid S)

end Parcel
end OAI.NumberTheory.RankCircuits.Pas
