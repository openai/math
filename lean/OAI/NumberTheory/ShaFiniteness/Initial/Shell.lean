module
public import OAI.NumberTheory.ShaFiniteness.Initial.Arc

/-!
# Detection on short bars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


private theorem thru {l : List Stamp} {t a b}
    (h : Stamp.Tiles t a b l) (P : ℝ → Prop) (pa : P a)
    (step : ∀ s ∈ l, s.t = t → a ≤ s.a → s.b ≤ b → P s.a → P s.b) :
    P b := by
  have le : ∀ {l a}, Stamp.Tiles t a b l → a ≤ b := by
    intro l
    induction l with
    | nil =>
      intro a h; exact le_of_eq h
    | cons s l ih =>
      rintro a ⟨_,rfl,h⟩
      exact s.lt.le.trans (ih h)
  induction l generalizing a with
  | nil => exact (show a = b from h) ▸ pa
  | cons s l ih =>
    obtain ⟨et,rfl,h⟩ := h
    apply ih h (step s (by simp) et le_rfl (le h) pa)
    exact fun v hv ht ha => step v (List.mem_cons_of_mem _ hv) ht (s.lt.le.trans ha)

/-- Positive margin along shell. -/
private theorem margin {b d e : ℝ} (hb : 0 < b) (h : d < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ≤ b, d + r*c < e := by
  obtain ⟨r,hr,k⟩ := exists_between (div_pos (sub_pos.mpr h) hb)
  refine ⟨r,hr,fun c hc => ?_⟩
  linarith [(lt_div_iff₀ hb).mp k, mul_le_mul_of_nonneg_left hc hr.le]

namespace Cutting
variable (u : Cutting)

theorem shell (T : Tape u.sq) [T.Valid] (v : FinPlace u.d.K)
    {l : List u.sq.menu} {a t : ℝ} (ha : 0 < a)
    (hl : Stamp.Tiles t a (a * v.1.val) (l.map Subtype.val))
    {d : ℝ} (hd : 0 < d) (h : d < t * Real.log v.1.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℝ, d ≤ w → ∀ x ∈ (u.band w).B.base v,
      (∀ s ∈ l, u.sq.hotEval v s w x ∈ ((u.plate s).base v).down r) →
      u.sq.hotDigit T v d w x ∈ ((u.band d).B.base v).down r := by
  have hb : 0 < a*v.1.val := mul_pos ha (by exact_mod_cast v.1.prop.pos)
  obtain ⟨r,hr,margin⟩ := margin hb h
  refine ⟨r,hr,fun w hw x hx k => ?_⟩
  obtain ⟨p⟩ := Splice.exists_of u v.1 hd.le (sub_nonneg.mpr hw) (add_sub_cancel d w)
  obtain ⟨c,hc,rfl⟩ := p.full.onto v x hx
  rw [p.digit]
  apply (p.left.spec v).sends.down
  let L := (p.X.B.base v).down r
  suffices g : p.orb a (a * v.1.val) (p.cut c) ∈ L by
    rw [(p.ends a ha).2] at g; exact g
  apply thru hl (fun b => p.orb a b (p.cut c) ∈ L)
  · rw [(p.ends a ha).1]; exact L.zero_mem
  intro s hs es i j g
  rw [← sub_add_cancel (p.orb a s.b (p.cut c)) (p.orb a s.a (p.cut c)),
    p.diff ha i s.lt.le j]
  refine L.add_mem (p.arc s hr.le (by rw [es]; exact margin _ j) hc ?_) g
  obtain ⟨s,hsl,rfl⟩ := List.mem_map.mp hs
  have k' := k s hsl
  rw [u.eval_hot, p.full.eye] at k'
  exact k'

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
