module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Probe
public import OAI.NumberTheory.RankCircuits.XL.Silk.Krull

/-! # Regular case -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {K R I J M N m : Span F} {x y z f g : F} {n : ℕ}
variable {V : Set (AbsoluteValue F ℝ)} {v : AbsoluteValue F ℝ}

namespace Local

/-- In a two-parameter ring, two parts of a saturated module that are
independent mod the maximal ideal have zero intersection. -/
private lemma transverse (l : Local R m) (gen : m = R * (⌜x⌝ + ⌜y⌝))
    (h : Noeth R J) (le : J ≤ frac R)
    (sat : ∀ a ∈ frac R, ⌜a⌝ * m ≤ J → a ∈ J)
    (o : Over R M) (u : M ≤ J) (p : Over R N) (w : N ≤ J)
    (e : M ⊓ (N + m*J) ≤ m*M) (f' : N ⊓ (M + m*J) ≤ m*N) :
    M ⊓ N = 0 := by
  have shift {M N : Span F} (o' : Over R M) (_ : M ≤ J)
      (p' : Over R N) (_ : N ≤ J)
      (_ : M ⊓ (N + m*J) ≤ m*M) (_ : N ⊓ (M + m*J) ≤ m*N) :
      M ⊓ N ≤ ⌜x⌝ * M := by
    clear o u p w e f'
    let T := M ⊓ (N + ⌜x⌝ * J)
    have small : FG R T := h.small (by silk) (by silk)
    refine le_trans (by silk) (l.nak small (by silk) ?_)
    by_cases ny : y = 0
    · silk
    intro a ha
    obtain ⟨b,hb,_⟩ := Span.mem_add_iff.mp (Span.mem_inf.mp ha).2
    have a₀ : a ∈ ⌜y⌝ * M + ⌜x⌝ * M := by silk
    have b₀ : b ∈ ⌜y⌝ * N + ⌜x⌝ * N := by silk
    obtain ⟨_,ga,da⟩ := Span.mem_add_iff.mp a₀
    obtain ⟨_,gb,db⟩ := Span.mem_add_iff.mp b₀
    obtain ⟨c,hc,rfl⟩ := mem_atom_mul.mp ga
    obtain ⟨d,hd,rfl⟩ := mem_atom_mul.mp gb
    have rel : y * (c-d) ∈ ⌜x⌝ * J := by
      rw [mul_sub]
      silk [a-y*d]
    obtain ⟨t,ht,et⟩ := mem_atom_mul.mp rel
    have g : t/y ∈ J := by
      refine sat _ (by silk [l.box.safe_frac,l.box.le_frac]) ?_
      silk
    silk
  apply l.nak_zero (h.small (by silk) (by silk))
  silk [shift o u p w e f', shift p w o u f' e, x⁻¹]

lemma principal (l : Local R m) (gen : m = R * (⌜x⌝ + ⌜y⌝))
    (h : Noeth R J) (le : J ≤ frac R)
    (sat : ∀ a ∈ frac R, ⌜a⌝ * m ≤ J → a ∈ J) :
    ∃ a ∈ J, J = R * ⌜a⌝ := by
  by_cases trivial : J ≤ m*J
  · exact ⟨0,by silk,by silk [l.nak_zero h.fg trivial]⟩
  obtain ⟨a,ha,na⟩ := SetLike.not_le_iff_exists.mp trivial
  let M := R * ⌜a⌝
  refine ⟨a,ha,le_antisymm (l.nak h.fg (show Over R M by silk) ?_) (by silk)⟩
  by_contra fail
  obtain ⟨b,hb,nb⟩ := SetLike.not_le_iff_exists.mp fail
  let N := R * ⌜b⌝
  have e : N ⊓ (M + m*J) ≤ m*N := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_mul_atom.mp (Span.mem_inf.mp hz).1
    silk [d⁻¹]
  have g : M ⊓ (N + m*J) ≤ m*M := by
    intro z hz
    obtain ⟨t,_,_⟩ := Span.mem_add_iff.mp (Span.mem_inf.mp hz).2
    obtain ⟨d,hd,rfl⟩ := mem_mul_atom.mp (Span.mem_inf.mp hz).1
    silk [d⁻¹]
  have disj := l.transverse gen h le sat (by silk) (by silk) (by silk) (by silk) g e
  obtain ⟨d,_,_,_⟩ := l.box.mem_frac.mp
    (show a/b ∈ frac R by silk [l.box.safe_frac])
  silk [d*a]

end Local

lemma Sheet.regular (s : Sheet V K R m) (gen : m = R * (⌜x⌝ + ⌜y⌝))
    (hn : 0 < n) (r : CutRoot V K n f) : Cartier K R n f := by
  have go (g : F) (rg : CutRoot V K n g) (hg : g ∈ R) : Cartier K R n g := by
    obtain ⟨p,hp,e⟩ := s.point.principal gen (s.noeth_vest hn rg hg)
      (by rw [s.cuts.field]; exact s.cuts.vest_le hn rg.mem)
      (fun _ h => s.saturate_vest hn rg.mem (s.cuts.field ▸ h))
    obtain ⟨pk,w⟩ := (s.cuts.mem_vest hn rg.mem).mp hp
    obtain ⟨t,ht,test⟩ := s.cuts.probe s.noeth hn rg hg
    have le := s.cuts.le_vest hn hg
    have b := s.cuts.box
    have np : p ≠ 0 := by silk
    refine ⟨p,pk,mul_ne_zero rg.ne (pow_ne_zero n np),w,?_⟩
    rw [mul_inv_rev, ← div_eq_mul_inv, ← inv_pow]
    exact test _ (by silk) (by silk)
  obtain ⟨x,hx,nx,h⟩ := s.cuts.twist_integral hn r.mem
  exact Cartier.untwist s.cuts.safe hx (go _ (r.twist s.cuts.safe nx hx) h)

end OAI.NumberTheory.RankCircuits.XL.Silk
