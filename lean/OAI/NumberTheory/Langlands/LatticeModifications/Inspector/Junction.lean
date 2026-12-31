module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Limit
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Joint exhaustion

Compatibility of the vertical criterion with transverse
intersections. Intersect the wide coupons *before* reducing:
when the *reduced* coupons together span, reduction commutes
with their intersection. This works even approximately!
No need to know that the wide coupons together span, or
how many width slices one would need to test this.
Crucial: rank-nullity for a *scalar* gives a bound on a
defect of intersection by a defect of spanning after reduction.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector


open PIT Filter Lamp.Shade
open scoped Ac

variable {B : Bench} {r : Lamp B}

private lemma inf_defect {X Y : r.C} (f : Mor X Y) (zero : r.τ.app Y = 0)
    (epi : f.Epic) (ker : f.ker = (r.τ.app X).range)
    (A B : Sb X) :
    r.gap (f.push A ⊓ f.push B) (f.push (A ⊓ B)) ≤
      r.gap ⊤ (f.push A ⊔ f.push B) := by
  let L := len r.C
  let g := r.τ.app X
  have le : f.push (A ⊓ B) ≤ f.push A ⊓ f.push B :=
    le_inf (f.push_mono inf_le_left) (f.push_mono inf_le_right)
  simp only [Lamp.gap,cost_of_zero _ zero,loss_inf,inf_eq_right.mpr le,top_inf_eq]
  apply mul_le_mul_of_nonneg_left _ r.pos.le
  change L.sb _ - L.sb _ ≤ L.sb _ - L.sb _

  have h (S : Sb X) : g.push S ≤ S ⊓ f.ker := by
    apply le_inf
    · have e := S.incl.range_seq (r.τ.app X)
      rw [S.range_incl] at e
      refine e.symm.trans_le ?_
      rw [nat]
      exact (Mor.range_seq_le ..).trans_eq S.range_incl
    · rw [ker,←Mor.push_top]
      exact g.push_mono le_top
  have inside := L.sb_mono (sup_le_sup (h A) (h B))
  rw [←Mor.push_sup] at inside

  have gL : L.sb g.ker = L.sb (⊤ : Sb Y) := by
    have F := L.sb_push_add f ⊤
    have G := L.sb_push_add g ⊤
    rw [top_inf_eq,Mor.push_top,epi.range,ker] at F
    rw [top_inf_eq,Mor.push_top] at G
    rw [add_comm] at G
    exact add_right_cancel (G.trans F.symm)

  have last : L.sb ((A ⊔ B) ⊓ g.ker) ≤ L.sb (⊤ : Sb Y) :=
    (L.sb_mono inf_le_right).trans_eq gL
  have split := L.modular (A ⊓ f.ker) (B ⊓ f.ker)
  rw [inf_inf_inf_comm A,inf_idem] at split
  linarith only [inside,last,split,L.modular A B,L.modular (f.push A) (f.push B),
    L.sb_push_add f A,L.sb_push_add f B,L.sb_push_add f (A ⊓ B),
    L.sb_push_add g (A ⊔ B)]


variable {a e d : ℝ}

private lemma tri {X : r.C} {U V W : Sb X} (ha : 0 ≤ a)
    (g : r.gap U V / a ≤ e) (h : r.gap V W / a ≤ d) :
    r.gap U W / a ≤ e + d := by
  apply (div_le_div_of_nonneg_right (r.gap_triangle U V W) ha).trans
  rw [add_div]
  exact add_le_add g h

private lemma inf_ne {X : r.C} (U V W : Sb X) :
    r.gap (U ⊓ W) (V ⊓ W) ≤ r.gap U V := by
  rw [←Lamp.gap_inf]
  rw [inf_inf_inf_comm,inf_idem]
  rw [inf_right_comm, Lamp.gap_inf]
  exact r.gap_mono inf_le_left _

private lemma sup_ne {X : r.C} (U V W : Sb X) :
    r.gap (U ⊔ W) (V ⊔ W) ≤ r.gap U V := by
  apply le_trans _ (r.gap_anti U (le_sup_left (b := W)))
  rw [Lamp.gap_def,Lamp.gap_def,Mor.push_sup]
  have : (V ⊔ W).proj.push W ≤ ⊥ := by rw [Mor.push_le_iff,Mor.pull_bot,Sb.ker_proj]; exact le_sup_right
  rw [bot_unique this,sup_bot_eq]

namespace Close
variable {X Y : r.C} {U V W T : Sb X}

private lemma mono (g : Close r U V a e) (h : e ≤ d) : Close r U V a d :=
  ⟨g.1.trans h, g.2.trans h⟩


private lemma via (g : Close r U V a e) (h : Close r V W a d)
    (ha : 0 ≤ a) : Close r U W a (e+d) :=
  ⟨tri ha g.1 h.1, (tri ha h.2 g.2).trans_eq (add_comm ..)⟩

private lemma contr {f : Sb X → Sb Y} (ne : ∀ U V, r.gap (f U) (f V) ≤ r.gap U V)
    (g : Close r U V a e) (ha : 0 ≤ a) : Close r (f U) (f V) a e :=
  ⟨(div_le_div_of_nonneg_right (ne ..) ha).trans g.1,
   (div_le_div_of_nonneg_right (ne ..) ha).trans g.2⟩

private lemma both {f : Sb X → Sb X → Sb X} (comm : ∀ U V, f U V = f V U)
    (ne : ∀ U V W, r.gap (f U W) (f V W) ≤ r.gap U V)
    (g : Close r U V a e) (h : Close r W T a d) (ha : 0 ≤ a) :
    Close r (f U W) (f V T) a (e+d) := by
  refine via (contr (f := fun u => f u W) (fun u v => ne u v W) g ha) ?_ ha
  rw [comm V W,comm V T]
  exact contr (f := fun u => f u V) (fun u v => ne u v V) h ha

end Close


private lemma junction {q : Lamp B} {u : r.Shade q} (su : u.Sound)
    {X : B.N} {U V : r.Cut X} {A B : q.Cut X}
    (g : Close r ((u.reduce X).push U) (u.incl.sub A) a e)
    (h : Close r ((u.reduce X).push V) (u.incl.sub B) a e)
    (span : q.gap ⊤ (A ⊔ B) / a ≤ e)
    (ha : 0 ≤ a) (he : 0 ≤ e) :
    Close r ((u.reduce X).push (U ⊓ V)) (u.incl.sub (A ⊓ B)) a
      ((e + (e+e)) + (e+e)) := by
  rw [su.exact.sub_inf]
  refine Close.via ?_ (Close.both inf_comm inf_ne g h ha) ha
  let f := u.reduce X
  constructor
  · have le : f.push (U ⊓ V) ≤ f.push U ⊓ f.push V :=
      le_inf (f.push_mono inf_le_left) (f.push_mono inf_le_right)
    change r.ν _ / _ ≤ _
    rw [cost_of_le _ le, zero_div]
    positivity
  · apply (div_le_div_of_nonneg_right (inf_defect f (su.kills _) (su.epic X)
      (su.ker X) U V) ha).trans
    refine tri ha ?_ (Close.both sup_comm sup_ne g h ha).2
    rw [←su.exact.sub_sup, ←u.incl.sub_top]
    have eq : r.gap _ _ = q.gap _ _ := su.cost_sub ⊤ (A ⊔ B)
    exact (congrArg (· / a) eq).trans_le span


variable {I : Type} {M : Machine I} {p q : Lamps M}
  {s : PIT.Station I} {u : Shades p q} {t : Scalars q}
  {v v' : ℕ+ → Plate p} {x : Qty} {k k' : Plate q}

abbrev full (q : Lamps M) : Scalars q := fun _ => AT.id _

private lemma full_map (u : Shades p q) (i : I) (X) :
    slitMap u (full q) i X = (u i).reduce X := by
  change (u i).reduce X ≫ₐ (u i).incl.map (aid _) = _
  rw [AF.map_aid,Mor.seq_aid]

theorem push_full (k : Plate q) : k.push (full q) = k := by
  funext i A
  exact Mor.aid_push _

private lemma unit_pos (s : PIT.Station I) (m : I → Supply.Marker) (i : I) : 0 < s.unit m i :=
  Finset.prod_pos fun _ _ => (s.s i).pos _

theorem Limit.slit (h : Limit s u (full q) v x k) (su : u.Sound s) (t : Scalars q) :
    Limit s u t v x (k.push t) := by
  intro A m hm ε pos
  filter_upwards [h A m hm ε pos] with n hn
  filter_upwards [hn,su] with i hi si
  rw [full_map] at hi
  change Close _ _ ((u i).incl.sub (((t i).app _).push _)) _ _
  rw [slitMap,Mor.seq_push,si.exact.sub_push]
  exact Close.contr ((p i).gap_push _) hi (unit_pos s m i).le


private lemma smaller {P Q : Plate p} {ε : ℝ} (h : OrdLE s x P Q)
    (pos : 0 < ε) (A m) (hm : OrdMark s x A m) :
    ∀ᶠ i in s.U.f, (p i).gap (P.cut i (A i)) (Q.cut i (A i)) / s.unit m i ≤ ε :=
  Filter.Tendsto.eventually (h A m hm) (ge_mem_nhds pos)

theorem Limit.replace (h : Limit s u t v x k) (su : u.Sound s)
    (a : OrdLE s x k k') (b : OrdLE s x k' k) :
    Limit s u t v x k' := by
  intro A m hm ε pos
  have half := half_pos pos
  filter_upwards [h A m hm _ half] with n hn
  filter_upwards [hn,su,smaller a half A m hm,smaller b half A m hm] with i hi si ai bi
  rw [←add_halves ε]
  refine Close.via hi ?_ (unit_pos s m i).le
  constructor
  · change (p i).ν _ / _ ≤ _
    rw [si.cost_sub]
    exact ai
  · change (p i).ν _ / _ ≤ _
    rw [si.cost_sub]
    exact bi

theorem Limit.redo (h : Limit s u t v x k)
    (a : ∀ n, OrdLE s x (v n) (v' n)) (b : ∀ n, OrdLE s x (v' n) (v n)) :
    Limit s u t v' x k := by
  intro A m hm ε pos
  have half := half_pos pos
  filter_upwards [h A m hm _ half] with n hn
  filter_upwards [hn,smaller (a n) half A m hm,smaller (b n) half A m hm] with i hi ai bi

  rw [←add_halves ε]
  have ha := (unit_pos s m i).le
  exact Close.via (Close.contr ((p i).gap_push _) ⟨bi,ai⟩ ha) hi ha

theorem Limit.inf (h : Limit s u (full q) v x k)
    (h' : Limit s u (full q) v' x k') (su : u.Sound s) (span : OrdLE s x ⊤ (k ⊔ k')) :
    Limit s u (full q) (fun n => v n ⊓ v' n) x (k ⊓ k') := by
  intro A m hm ε pos
  have he : 0 < ε/5 := by positivity
  filter_upwards [h A m hm _ he, h' A m hm _ he] with n hn hn'
  filter_upwards [hn, hn', su, smaller span he A m hm] with i hi hi' si qi
  rw [full_map] at hi hi' ⊢
  exact (junction si hi hi' qi (unit_pos s m i).le he.le).mono (by linarith)

theorem Limit.all (su : u.Sound s) :
    Limit s u (full q) (fun _ => (⊤ : Plate p)) x ⊤ := by
  intro A m _ ε pos
  apply Eventually.of_forall
  intro n
  filter_upwards [su] with i si
  rw [full_map]
  change Close _ (((u i).reduce _).push ⊤) ((u i).incl.sub ⊤) _ _
  rw [Mor.push_top,(si.epic _).range,AF.sub_top]
  have : ∀ (X) (U : Sb X), (p i).gap U U / s.unit m i ≤ ε := by
    intro X U
    rw [Lamp.gap,cost_of_le _ le_rfl,zero_div]
    exact pos.le
  exact ⟨this _ _,this _ _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
