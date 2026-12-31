module

public import OAI.NumberTheory.Langlands.Law.Heavy
public import OAI.NumberTheory.Langlands.Law.Pass
public import OAI.NumberTheory.Langlands.Law.Field

/-!
# Gain using two rows and purity
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Pivot

open scoped Ac
open Row

variable {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
variable [Serre.Available.{0}]
variable {F G : AF C A}

theorem field_shrink {p} (h : p ∈ fieldSet F G) (v : Pivot F G) (K : Sb v.l) :
    p (v.shrink K) ≤ p v := by
  obtain ⟨I,U,W,t,_,rfl⟩ := h
  let j := via U W
  have e : ((v.shrink K).map j).block t = j.map K.incl ≫ₐ (v.map j).block t := by
    change j.map (K.incl ≫ₐ v.src) ≫ₐ _ = _
    rw [j.map_seq,Mor.seq_assoc]
    rfl
  change points t ((v.shrink K).map j) ≤ _
  rw [points,e]
  exact (len _).rk_seq_le_right ..

variable [QLinear A] [AllLengths A] [ComparisonAPI] (hs : HasSeed A)
include hs

theorem field_pass (v : Pivot F G) (f : Mor v.r v.l)
    (h : Pass F G v.src (v.dst ≫ₐ f)) :
    ∃ p ∈ fieldSet F G, len A v.l ≤ p v := by
  obtain ⟨I,U,W,t,w,e⟩ := h.realize hs
  refine ⟨_,⟨I,U,W,t,w,rfl⟩,?_⟩
  rw [AF.map_seq,← Mor.seq_assoc (t.app _),← Mor.seq_assoc] at e
  rw [← (via_scales w).len_eq,← Length.rk_aid,← e]
  exact (len _).rk_seq_le_left ..

variable (rows : Supply A)
include rows

theorem Heavy.gain {v : Pivot F G} (h : v.Heavy (len A v.l)) :
    ∃ p ∈ fieldSet F G, len A v.l ≤ p v := by
  obtain ⟨W,f,w,k⟩ := rows v.r v.l
  obtain ⟨q,r,s⟩ := field_pass hs (v.map (tRight W)) _ (h.pass w k)
  change len A (v.l ⊗ₒ W) ≤ _ at s
  rw [len_tObj,w,mul_one] at s
  exact ⟨_,holdsField_battery w F G q r,s⟩

theorem gain (v : Pivot F G) {r d} (h : v.Low r) (pos : 0 < d) (l : d + d ≤ r) :
    ∃ p ∈ fieldSet F G, d ≤ p v := by
  obtain ⟨Y,y⟩ := AllLengths.exists_len (C := A) (len A v.l - d)
    (by linarith only [l,pos,h.left])
  obtain ⟨W,f,w,k⟩ := rows v.l Y
  let u := v.map (tRight W)
  have b : len A (Y ⊗ₒ W) = len A v.l - d := by rw [len_tObj,w,mul_one,y]
  have m : len A (u.shrink f.ker).l = d := by
    change (len A).sb f.ker = d
    rw [k.ker w (by rw [b]; exact sub_le_self _ pos.le),b,sub_sub_cancel]
  obtain ⟨q,z,s⟩ := Heavy.gain hs rows (v := u.shrink f.ker)
    (by rw [m]; exact Low.heavy h w k (by linarith only [l,b]))
  rw [m] at s
  exact ⟨_,holdsField_battery w F G q z,s.trans (field_shrink z u _)⟩

end OAI.NumberTheory.Langlands.Law.Pivot
