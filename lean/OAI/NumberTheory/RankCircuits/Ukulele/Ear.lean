module
public import OAI.NumberTheory.RankCircuits.Ukulele.Spool

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Square.Uke
set_option synthInstance.maxSize 4096

open NSA Growth
variable {z : Station} {p : z.Scope}
namespace Spool
variable (s : Spool p)
open HX
variable {o : Obs z.G}
local notation "op(" A ")" => z.C.act (z.track A)
local notation "P" => z.C.Pin o z.w
local notation "val" => Zone.val (z.v p.w)

/-- Local carry equivalence with witness of double width. -/
def Tone (x y : P) := ∃ t ∈ₕ z.v p.double, x - y = op(s.gap) t

variable {x y : z.C.Pin o z.w}

theorem raise (t : P) :
    op(s.gap) t = p.raise t - op(s.wheel) t := by
  rw [s.gap_eq,z.track_add (z.ok_natMat _) s.ok.neg,z.track_neg s.ok,
    Station.Scope.raise,z.rung_track,act_add_map,act_neg_map,sub_eq_add_neg]

@[refl] theorem Tone.refl (x : P) : s.Tone x x :=
  ⟨0,Zone.zero_mem _,by simp⟩

variable {s} in
@[symm] theorem Tone.symm (a : s.Tone x y) : s.Tone y x := by
  obtain ⟨t,m,e⟩ := a
  exact ⟨_,Zone.neg_mem _ m,by rw [act_neg,← e,neg_sub]⟩

variable {s} in
theorem Tone.trans {w} (a : s.Tone x y) (b : s.Tone y w) : s.Tone x w := by
  obtain ⟨t,m,e⟩ := a; obtain ⟨u,n,g⟩ := b
  exact ⟨_,Zone.add_mem _ m n,by rw [act_add,← e,← g]; abel⟩

/-- Pins of single width inject modulo equivalence, by digit uniqueness. -/
theorem separate (a b : (z.V p.w).El o) (e : s.Tone (val a) (val b)) : a = b := by
  obtain ⟨t,m,g⟩ := e
  have r {u} (h : z.Width u) (l : z.v p.w ≤ z.v u) (n : t ∈ₕ z.v u) :
      p.raise t ∈ₕ z.v u := by
    rw [← sub_add_cancel (p.raise t) (op(s.wheel) t), ← s.raise, ← g]
    exact Zone.add_mem _ (l (Zone.sub_mem _ (Zone.val_mem _ a) (Zone.val_mem _ b)))
      ((z.vx_descent (s.pass h)).num n)
  have n := p.raise_restrict m (r (by trop) p.v_le_double m)
  rw [← Zone.val_inj,← sub_eq_zero,g,p.raise_zero p.width n (r p.width le_rfl n),act_zero]

/-- Carried short matrices give equivalent outputs. -/
theorem chimes {A B : z.mat} (a : z.OK A) (b : z.OK B)
    (u : z.ht A ≤ₐ[z.sharp.v] p.double) (v : z.ht B ≤ₐ[z.sharp.v] p.double)
    (c : Chain s.gap A B) (m : x ∈ₕ z.v p.w) : s.Tone (op(A) x) (op(B) x) := by
  obtain ⟨C,n,e⟩ := c
  rw [show A-B = A + -B by standardize; rw [sub_eq_add_neg]] at e
  have h := s.back C (by rw [← e]; trop)
  have r : z.Pass p.w p.double C := ⟨p.width,by trop,n,by trop⟩
  refine ⟨_,(z.vx_descent r).num m,?_⟩
  rw [← act_comp,← z.track_mul s.pass_gap.ok n,← e,z.track_add a b.neg,z.track_neg b,
    act_add_map,act_neg_map,sub_eq_add_neg]

/-- Wheel instead of radix on the second digit. -/
def ear : z.V p.double ⟶ₕ z.V p.w :=
  ((Hom.id _).copair (z.vx p.w p.w s.wheel)).comp (p.wind p.width).symm.hom

theorem ear_wind (a : (z.V p.w ×ₕ z.V p.w).El o) :
    s.ear (p.wind p.width a) = a.fst + z.vx p.w p.w s.wheel a.snd := by
  simp [ear]

/-- Action: matrix from single to double width, then read. -/
def hear (A : z.mat) : (z.V p.w).End :=
  s.ear.comp (z.vx p.w p.double A)

@[legal] theorem legal_hear : Legal s.hear := by unfold hear; legal

/-- For a passing matrix, equivalence with even a single-width witness. -/
theorem heard {A} (h : z.Pass p.w p.double A) (a : (z.V p.w).El o) :
    ∃ t ∈ₕ z.v p.w, op(A) (val a) - val (s.hear A a) = op(s.gap) t := by
  obtain ⟨b,e⟩ := (p.wind p.width).surjective (z.vx p.w p.double A a)
  refine ⟨_,Zone.val_mem _ b.snd,?_⟩
  rw [hear, Hom.comp_apply, ← z.vx_val h,← e, p.wind_val,s.ear_wind,Zone.val_add,
    z.vx_val (s.pass p.width), s.raise]
  abel

theorem hears {A} (h : z.Pass p.w p.double A) (a : (z.V p.w).El o) :
    s.Tone (op(A) (val a)) (val (s.hear A a)) := by
  obtain ⟨t,m,e⟩ := s.heard h a
  exact ⟨_,p.v_le_double m,e⟩

end Spool
end OAI.NumberTheory.RankCircuits.Square.Uke
