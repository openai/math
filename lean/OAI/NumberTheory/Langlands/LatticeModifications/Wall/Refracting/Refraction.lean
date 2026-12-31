module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vein
import OAI.NumberTheory.Langlands.AG.WeakCut
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

/-!
# Arithmetic of paid sections

Tiny bookkeeping for combining sections; like `Shade` in the AG
cone theory, with exact prices retained on arcs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refracting
open _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

abbrev Reading (X : Space k) := (A : ValEnv k) → X A.R → ℝ

def along (f : Y ⟶ X) (p : Reading X) : Reading Y := fun A y => p A (f.app y)

/-- A line section in an integral class, with its exact support and
price (when the generic point is in the support). -/
def Hit (l : EPic G) (U : Set X.Pt) (p : Reading X) : Prop :=
  ∃ L : ELine G, L.cls = l ∧ ∃ s, L.sheaf.Inv s ∧ s.nonvanishing = U ∧
  ∀ A x, point x ⊥ ∈ U → (Notch.mk L s 1).price A x = p A x

namespace Hit
variable {l l' : EPic G} {U V : Set X.Pt} {p q : Reading X}

lemma zero : Hit (0 : EPic G) Set.univ 0 := by
  let s : (QC.unit X).Sec :=
    ⟨fun {A} _ => (1 : A), fun φ _ => φ.hom.map_one⟩
  refine ⟨ELine.one G,rfl,s,fun _ _ _ _ _ => rfl,Set.eq_univ_iff_forall.mpr ?_,?_⟩
  · intro x
    induction x using Pt.inductionField with
    | point K x =>
      exact (s.point_mem_nonvanishing_bot (ELine.one G).isLine.isBundle x).mpr
        (show (1:K) ≠ 0 from one_ne_zero)
  intro A x _
  rw [Notch.price_eq _ A x (QC.Line.Frame.one x)]
  change 1 * A.val (A.ι 1) = 0
  rw [A.val_isUnit isUnit_one,mul_zero]

lemma add (a : Hit l U p) (b : Hit l' V q) :
    Hit (l+l') (U ∩ V) (p+q) := by
  obtain ⟨L,rfl,s,hs,rfl,f⟩ := a
  obtain ⟨M,rfl,t,ht,rfl,g⟩ := b
  refine ⟨L.mul M,rfl,s.tensor t,hs.tensor ht,s.nonvanishing_tensor t M.isLine.isBundle,?_⟩
  intro A x hx
  obtain ⟨u⟩ := QC.Line.Frame.nonempty L.val x
  obtain ⟨v⟩ := QC.Line.Frame.nonempty M.val x
  change _ = p A x + q A x
  rw [← f A x hx.1, ← g A x hx.2]
  rw [Notch.price_eq _ A x (u.mul v), Notch.price_eq _ A x u,Notch.price_eq _ A x v]
  have u0 := (Notch.mk L s 1).coeff_ne_zero A x hx.1 u
  have v0 := (Notch.mk M t 1).coeff_ne_zero A x hx.2 v
  have e : (u.mul v).coeff ((s.tensor t).eval x) = u.coeff (s.eval x) * v.coeff (t.eval x) :=
    u.coeff_mul v _ _
  dsimp only at *
  rw [e,A.ι_mul,A.val_mul (mt A.ι_eq_zero.mp u0) (mt A.ι_eq_zero.mp v0),mul_add]

lemma span (a : Hit l U p) (L : ELine G) (hL : L.cls = l) :
    ∃ s, L.sheaf.Inv s ∧ s.nonvanishing = U ∧
    ∀ A x, point x ⊥ ∈ U → (Notch.mk L s 1).price A x = p A x := by
  obtain ⟨M,rfl,s,hs,rfl,f⟩ := a
  obtain ⟨i⟩ := (ELine.cls_eq_iff M L).mp hL.symm
  let j : M.sheaf.val ≅ L.sheaf.val := (EQC.forget G).mapIso i
  refine ⟨_, hs.map i.hom, s.nonvanishing_map_iso j, ?_⟩
  intro A x hx
  obtain ⟨u⟩ := QC.Line.Frame.nonempty M.val x
  rw [← f A x hx, Notch.price_eq _ A x (u.transport (L':=L.val) j), Notch.price_eq _ A x u]
  change 1 * A.val (A.ι (u.coeff (j.inv.app x (j.hom.app x (s.eval x))))) = _
  rw [QC.inv_hom_app]

lemma nsmul (a : Hit l U p) {n : ℕ} (hn : 0 < n) : Hit (n • l) U (n • p) := by
  induction n,hn using Nat.le_induction with
  | base => simpa
  | succ n _ ih =>
    simpa only [succ_nsmul,Set.inter_self] using ih.add a

lemma pull (a : Hit l U p) {f : Y ⟶ X} (F : GD.Map H G f) :
    Hit (EPic.pull F l) (ptMap f ⁻¹' U) (along f p) := by
  obtain ⟨L,rfl,s,hs,rfl,g⟩ := a
  let n := Notch.mk L s (1:ℝ)
  let m := n.pull F
  refine ⟨m.line,rfl,m.sec, hs.pull F,n.nonvanishing_pull F, ?_⟩
  intro A x hx
  exact (n.price_pull F A x).trans (g A (f.app x) hx)

lemma shift (a : Hit l U p) (e : ∀ A x, point x ⊥ ∈ U → p A x = q A x) : Hit l U q := by
  obtain ⟨L,rfl,s,h,d,g⟩ := a
  exact ⟨L,rfl,s,h,d,fun A x hx => (g A x hx).trans (e A x hx)⟩

end Hit

def Lit (r : EPicR G) (U : Set X.Pt) (p : Reading X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ l, n • r = RealCoeff.of l ∧ Hit l U (n • p)

namespace Lit

variable {l : EPic G} {r r' : EPicR G} {U V : Set X.Pt} {p q : Reading X}

lemma of_hit (a : Hit l U p) : Lit (RealCoeff.of l) U p :=
  ⟨1,Nat.zero_lt_one,l,one_smul ..,by rwa [one_smul]⟩

lemma zero : Lit (0 : EPicR G) Set.univ 0 := by
  rw [← map_zero RealCoeff.of]; exact of_hit Hit.zero

lemma hit (a : Lit (RealCoeff.of l) U p) : ∃ n : ℕ, 0 < n ∧ Hit (n • l) U (n • p) := by
  obtain ⟨m,hm,l',e,a⟩ := a
  rw [← map_nsmul] at e
  obtain ⟨n,hn,d⟩ := RealCoeff.of_eq_of.mp e
  exact ⟨n*m,mul_pos hn hm,by rw [mul_smul,d,mul_smul]; exact a.nsmul hn⟩

lemma add (a : Lit r U p) (b : Lit r' V q) :
    Lit (r+r') (U∩V) (p+q) := by
  obtain ⟨m,hm,l,e,a⟩ := a
  obtain ⟨n,hn,l',d,b⟩ := b
  refine ⟨n*m,mul_pos hn hm,n • l + m • l',?_,?_⟩
  · rw [smul_add, mul_smul,e, mul_comm n m, mul_smul,d, map_add,map_nsmul,map_nsmul]
  rw [smul_add,mul_smul,mul_comm n m,mul_smul]
  exact (a.nsmul hn).add (b.nsmul hm)

lemma nsmul_iff {n : ℕ} (hn : 0 < n) : Lit (n • r) U (n • p) ↔ Lit r U p := by
  constructor
  · rintro ⟨m,hm,l,e,a⟩
    exact ⟨m*n,mul_pos hm hn,l,by rwa [mul_smul], by rwa [mul_smul]⟩
  intro a
  induction n,hn using Nat.le_induction with
  | base => simpa
  | succ n _ ih =>
    simpa only [succ_nsmul,Set.inter_self] using ih.add a

lemma smul (a : Lit r U p) {c : ℝ} (hc : 0 < c) (rat : ∃ t : ℚ, c = t) :
    Lit (c • r) U (c • p) := by
  obtain ⟨t,rfl⟩ := rat
  have pt : 0 < t := by exact_mod_cast hc
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr pt).le
  have e : (t.den : ℝ) * t = (n : ℝ) := by
    have e' := t.den_mul_eq_num
    rw [hn] at e'
    exact_mod_cast e'
  have np : 0 < n := by have := Rat.num_pos.mpr pt; omega
  rw [← nsmul_iff t.den_pos, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul,e,
      Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,nsmul_iff np]
  exact a

lemma pull (a : Lit r U p) {f : Y ⟶ X} (F : GD.Map H G f) :
    Lit (EPicR.pull F r) (ptMap f ⁻¹' U) (along f p) := by
  obtain ⟨n,hn,l,e,a⟩ := a
  exact ⟨n,hn,EPic.pull F l,by rw [← map_nsmul,e,EPicR.pull_of], a.pull F⟩

lemma shift (a : Lit r U p) (e : ∀ A x, point x ⊥ ∈ U → p A x = q A x) : Lit r U q := by
  obtain ⟨n,hn,l,d,a⟩ := a
  exact ⟨n,hn,l,d,a.shift (fun A x hx => congrArg (n • ·) (e A x hx))⟩

lemma of_notch (n : Notch G) (h : n.Valid) :
    Lit n.cls n.sec.nonvanishing n.price := by
  let m : Notch G := { n with rate := 1 }
  have a : Hit n.line.cls n.sec.nonvanishing m.price :=
    ⟨n.line,rfl,n.sec,h.invariant,rfl,fun _ _ _ => rfl⟩
  refine ((of_hit a).smul h.pos h.rat).shift fun A x _ => ?_
  change n.rate * (1 * _) = _
  rw [one_mul]; rfl

lemma notch (a : Lit r U p) :
    ∃ n : Notch G, n.Valid ∧ n.cls = r ∧ n.sec.nonvanishing = U ∧
    ∀ A x, point x ⊥ ∈ U → n.price A x = p A x := by
  obtain ⟨n,hn,_,e,L,rfl,s,hs,rfl,f⟩ := a
  have v : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨⟨L,s,(n : ℝ)⁻¹⟩, ⟨inv_pos.mpr v,⟨(n : ℚ)⁻¹, ?_⟩,hs⟩, ?_, rfl, ?_⟩
  · change (n:ℝ)⁻¹ = _
    rw [Rat.cast_inv,Rat.cast_natCast]
  · change (n:ℝ)⁻¹ • RealCoeff.of L.cls = _
    rw [←e,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ v.ne']
  intro A x hx
  have k := f A x hx
  change 1 * _ = n • (p A x) at k
  rw [one_mul,nsmul_eq_mul] at k
  change (n:ℝ)⁻¹ * _ = _
  rw [k,inv_mul_cancel_left₀ v.ne']

lemma sum {ι} [Fintype ι] {r : ι → EPicR G} {U : ι → Set X.Pt} {p : ι → Reading X}
    (a : ∀ i, Lit (r i) (U i) (p i)) :
    Lit (∑ i, r i) (⋂ i, U i) (∑ i, p i) := by
  classical
  suffices ∀ s : Finset ι, Lit (∑ i ∈ s, r i) (⋂ i ∈ s, U i) (∑ i ∈ s, p i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using zero (G := G)
  | insert i s hi ih =>
    simpa [hi] using (a i).add ih

end Lit
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refracting
