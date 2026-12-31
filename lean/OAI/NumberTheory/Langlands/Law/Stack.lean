module

public import OAI.NumberTheory.Langlands.Law.Low
public import OAI.NumberTheory.Langlands.Law.Field
public import OAI.NumberTheory.Langlands.Law.Tri

/-!
# Stacking two copies of the diagrams
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
variable {C A : Ac.{0}}

namespace tri

variable {X Y Z W X' Y' Z' W' : C}

theorem pre (f : Mor X Y) (h : Mor X W) (g : Mor Z W)
    (l : Mor X' X) (r : Mor Z' Z) :
    bip.map l r ≫ₐ tri f h g = tri (l ≫ₐ f) (l ≫ₐ h) (r ≫ₐ g) := by
  refine bip.ext_in ?_ ?_
  · simp [fst]
  · simp [snd]
    apply bip.ext_out <;> simp

variable [Abel C] [Measured C]

theorem rk_tail (f : Mor X Y) (h : Mor X W) (g : Mor Z W)
    (q : Mor W W') (e : q.ker = h.push f.ker) :
    (len C).rk (tri f h g) = (len C).rk f + (len C).sb q.ker + (len C).rk (g ≫ₐ q) := by
  rw [rk,← e,gap,Sb.rk_eq,Sb.rk_eq,inf_comm]
  linarith only [(len C).rk_seq_add g q]

end tri

namespace Pivot

open CategoryTheory.Langlands

variable {F G : AF C A}

abbrev twice (A : Ac.{0}) := (AF.id A).bipTwo (AF.id A)

variable (t s u : AT F G)

def stack : AT (F.seq (twice A)) (G.seq (twice A)) where
  app x := tri (t.app x) (s.app x) (u.app x)
  natural := fun f => by
    change bip.map (F.map f) (F.map f) ≫ₐ _ = _ ≫ₐ bip.map (G.map f) (G.map f)
    rw [tri.pre,tri.post,t.natural,s.natural,u.natural]

theorem stack_block (v : Pivot F G) :
    (v.map (twice A)).block (stack t s u) = tri (v.block t) (v.block s) (v.block u) := by
  change bip.map v.src v.src ≫ₐ tri _ _ _ ≫ₐ bip.map v.dst v.dst = _
  rw [tri.post,tri.pre]
  rfl

section
variable [Tensor A]

def twiceAmp (W : A) : AI ((twice A).seq (tRight W)) (tRight (bip W W)) :=
  let a : AI ((twice A).seq (tRight W)) ((tRight W).seq (twice A)) :=
    ⟨fun x => (tRight W).bipIso x x,fun f => (tRight W).bipIso_natural f f⟩
  let b : AI (tRight (bip W W)) ((tRight W).seq (twice A)) :=
    ⟨fun x => (tLeft x).bipIso W W,fun {x y} f =>
      let u : AT (tLeft x) (tLeft y) := ⟨fun _ => f ▷ₐ _, fun g =>
        (wl_seq_wr f g).trans (wr_seq_wl f g).symm⟩
      u.app_bip W W⟩
  a.trans b.symm

variable [Abel A] [Measured A] [TensorMeasured A] [AllLengths A]
variable [Serre.Available.{0}]

theorem field_twice (r : AT (F.seq (twice A)) (G.seq (twice A))) :
    (fun v => (1 / 2 : ℝ) * points r (v.map (twice A))) ∈ fieldSet F G := by
  obtain ⟨W,w⟩ := AllLengths.exists_len (C := A) _ (by norm_num : 0 ≤ (1 / 2 : ℝ))
  let p := fun v : Pivot F G => (1 / 2 : ℝ) * points r (v.map (twice A))
  have h : Candidate p ((twice A).seq (tRight W)) :=
    ⟨r.post (tRight W),funext fun v => by
      unfold p
      rw [← w]
      exact (points_seq (tRight_scales W) (v.map (twice A)) r).symm⟩
  obtain ⟨u,e⟩ := h.iso (twiceAmp W)
  change p ∈ fieldSet F G
  exact e.symm ▸ holdsField_battery (by rw [Length.bip,w]; norm_num) F G _ (field_now u)

end

variable [Abel A]

def cutout (v : Pivot F G) (t s : AT F G) : Sb v.r :=
  (v.block s).push (v.block t).ker

variable {B : Ac.{0}} [Abel B] [Measured B]

variable [Measured A] {j : AF A B}

theorem after_stack (hj : j.Scales 1) (v : Pivot F G) (z : AT (F.seq j) (G.seq j)) :
    points (stack (t.post j) (s.post j) z) ((v.map j).map (twice B)) =
      points t v + (len A).sb (v.cutout t s) + points z ((v.delete (v.cutout t s)).map j) := by
  let S := v.cutout t s
  have e : (j.map S.proj).ker =
      (j.map (v.block s)).push (j.map (v.block t)).ker := by
    rw [← hj.exact.sub_eq_ker_proj]
    exact (hj.exact.sub_push ..).trans (congrArg _ (hj.exact.sub_ker _))
  have b : ((v.delete (v.cutout t s)).map j).block z = (v.map j).block z ≫ₐ j.map S.proj := by
    change _ ≫ₐ _ ≫ₐ j.map (v.dst ≫ₐ S.proj) = _
    rw [j.map_seq,← Mor.seq_assoc (z.app _),← Mor.seq_assoc]
    rfl
  rw [points,stack_block,block_map,block_map,tri.rk_tail _ _ _ _ e,hj.rk_eq,
    ← hj.exact.sub_eq_ker_proj,hj.sb_eq,← b]
  rfl

-- Score against the kernel pivot measures size of the cutout.
theorem cutout_focus (hj : j.Scales 1) (v : Pivot F G) (z : AT (F.seq j) (G.seq j)) :
    (len B).sb ((v.map j).cutout (t.post j) z) =
      points z ((v.shrink (v.block t).ker).map j) := by
  rw [cutout,block_map,← hj.exact.sub_ker]
  let K := (v.block t).ker

  have b : ((v.shrink (v.block t).ker).map j).block z =
      j.map K.incl ≫ₐ (v.map j).block z := by
    change j.map (K.incl ≫ₐ v.src) ≫ₐ _ = _
    rw [j.map_seq,Mor.seq_assoc]
    rfl
  rw [points,b,Length.rk,Mor.range_seq]
  rfl

variable [Serre.Available.{0}] [Tensor A] [TensorMeasured A] [AllLengths A]

theorem field_stack {p} (h : p ∈ fieldSet F G) :
    (fun v => (1 / 2 : ℝ) *
      (points t v + (len A).sb (v.cutout t s) + p (v.delete (v.cutout t s)))) ∈
    fieldSet F G := by
  obtain ⟨I,U,W,z,w,rfl⟩ := h
  let j := via U W
  let r := stack (t.post j) (s.post j) z
  have m := holdsField_via w F G _ (field_twice r)
  unfold r j at m
  simp only [after_stack t s (via_scales w)] at m
  exact m

end Pivot
end OAI.NumberTheory.Langlands.Law

