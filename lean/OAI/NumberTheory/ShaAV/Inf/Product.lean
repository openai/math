module

public import OAI.NumberTheory.ShaAV.Inf.Pair
public import OAI.NumberTheory.ShaAV.Inf.Push
public import OAI.NumberTheory.ShaAV.PV.ProdMap

/-!
# Infinitesimal points commute with products
-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

variable {X Y Z : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  (p : (X.prod Y).Inf R)

local notation "mkIdx" => toLex (α := X.ι × Y.ι)

def fst : X.Inf R := p.push (X.reg_fst Y)
def snd : Y.Inf R := p.push (X.reg_snd Y)

@[simp] lemma fst_base : p.fst.base = p.base.1 := rfl
@[simp] lemma snd_base : p.snd.base = p.base.2 := rfl

lemma fst_coord (i : X.ι) :
    p.fst.coord i = p.coord (mkIdx (i, Y.lead p.base.2)) := by
  let j := Y.lead p.base.2
  let g := Y.var j ∘ Prod.snd (α := X)
  have he (i : X.ι) :
      g * (X.var i ∘ Prod.fst) = (X.prod Y).var (mkIdx (i,j)) :=
    mul_comm _ _
  have hg : (X.prod Y).Presents X Prod.fst 1 g := by
    intro i; rw [he]; exact PV.var_mem _ _
  have h := p.form_presents (X.reg_fst Y) hg i
  rw [he, form_var, factor, he, form_var,
    show mkIdx (X.lead p.base.1, j) = (X.prod Y).lead p.base from (X.prod_lead Y _).symm,
    p.norm, one_mul] at h
  exact h.symm

lemma snd_coord (j : Y.ι) :
    p.snd.coord j = p.coord (mkIdx (X.lead p.base.1, j)) := by
  let i := X.lead p.base.1
  let g := X.var i ∘ Prod.fst (β := Y)
  have he (j : Y.ι) :
      g * (Y.var j ∘ Prod.snd) = (X.prod Y).var (mkIdx (i,j)) := rfl
  have hg : (X.prod Y).Presents Y Prod.snd 1 g := by
    intro j; rw [he]; exact PV.var_mem _ _
  have h := p.form_presents (X.reg_snd Y) hg j
  rw [he, form_var, factor, he, form_var,
    show mkIdx (i, Y.lead p.base.2) = (X.prod Y).lead p.base from (X.prod_lead Y _).symm,
    p.norm, one_mul] at h
  exact h.symm

@[simp] lemma pair_fst (a : X.Inf R) (b : Y.Inf R) : (a.pair b).fst = a :=
  ext fun i => by rw [fst_coord, pair_coord, pair_base, b.norm, mul_one]

@[simp] lemma pair_snd (a : X.Inf R) (b : Y.Inf R) : (a.pair b).snd = b :=
  ext fun j => by rw [snd_coord, pair_coord, pair_base, a.norm, one_mul]

@[simp] lemma fst_pair_snd : p.fst.pair p.snd = p := by
  apply ext
  intro ij
  obtain ⟨⟨i,j⟩,rfl⟩ := (mkIdx).surjective ij
  rw [pair_coord, fst_coord, snd_coord, p.prod_coord_mul,
    show mkIdx (X.lead p.base.1, Y.lead p.base.2) = (X.prod Y).lead p.base from
      (X.prod_lead Y _).symm, p.norm, mul_one]

lemma ext_prod {p q : (X.prod Y).Inf R} (h : p.fst = q.fst) (k : p.snd = q.snd) :
    p = q := by rw [← p.fst_pair_snd, h,k,q.fst_pair_snd]

lemma push_pair {f : Z → X} {g : Z → Y} (p : Z.Inf R) (h : Z.Reg X f) (k : Z.Reg Y g) :
    p.push (h.pair k) = (p.push h).pair (p.push k) := by
  apply ext_prod
  · rw [pair_fst]
    exact p.push_push (h.pair k) (X.reg_fst Y)
  · rw [pair_snd]
    exact p.push_push (h.pair k) (X.reg_snd Y)

end SAV.PV.Inf
