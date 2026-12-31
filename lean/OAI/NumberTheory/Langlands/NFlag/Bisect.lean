module

public import OAI.NumberTheory.Langlands.SwapRoll
import OAI.NumberTheory.Langlands.NFlag.Variance

/-! # Splitting array flags according to one bit -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.NFlag

open scoped Ac
open Law.Swap
open bipro

variable {A : Ac.{0}} [Abel A] {X : A} {n : ℕ}
local notation "ν" => Length.sb (len A)

section


variable (G : NFlag n (Twin X))

def half (tight s : Bool) : NFlag n (Sb X) :=
  match tight with
  | false => G.map (project · s) (proj _ s).push_mono
      (by rw [project, Mor.push_top]; exact (proj_epic _ s).range)
      (by rw [project, Mor.push_bot])
  | true => G.map (single · s) (incl _ s).pull_mono
      (by rw [single, Mor.pull_top])
      (by rw [single, Mor.pull_bot]; exact (incl_monic _ s).ker)

private theorem mem_half (tight s) (k) (x : El X) :
    x ∈ (G.half tight s).ge k ↔ ∃ y ∈ G.ge k, proj (fun _ => X) s y = x ∧
      (tight = true → ∀ b, b ≠ s → proj (fun _ => X) b y = 0) := by
  cases tight
  · simpa using! (Mor.mem_push (S := G.ge k) (f := proj (fun _ => X) s) (y := x))
  change incl (fun _ => X) s x ∈ G.ge k ↔ _
  constructor
  · intro h
    refine ⟨_, h, by simp, fun _ b hb => ?_⟩
    exact proj_incl_apply_ne _ hb _
  · rintro ⟨y, h, rfl, z⟩
    suffices incl (fun _ => X) s (proj (fun _ => X) s y) = y by rwa [this]
    refine el_ext fun b => ?_
    by_cases e : b = s
    · simp [e]
    · simp [proj_incl_apply_ne _ e, z rfl b e]

def gather : Twin (copies (Fin n) X) :=
  Twin.stack (fun i => G.ge (i.val+1))

theorem project_gather (s) :
    project G.gather s = (G.half false s).roll := Twin.project_stack ..

theorem single_gather (s) :
    single G.gather s = (G.half true s).roll := Twin.single_stack ..

end

variable {Y Z : Type} [Fintype Y] [Fintype Z]
  (F : NFlag n (Sb (copies Y X))) (e : Y ≃ Bool × Z)

local notation "p" => proj (fun _ => X)

theorem unpack_apply (u : El (copies Y X)) (b z) :
    p z (proj (fun _ => copies Z X) b ((copies.packProd X e).inv u)) =
      p (e.symm (b,z)) u := by
  rw [← Mor.seq_apply, ← copies.pack_project e, Mor.seq_apply]
  simp

theorem mem_half_head (o : LinearOrder Z) (tight s z) (k) (x : El X) :
    x ∈ (((F.group e).half tight s).head o z).ge k ↔
      ∃ u ∈ F.ge k, p (e.symm (s,z)) u = x ∧
        (∀ j, z < j → p (e.symm (s,j)) u = 0) ∧
        (tight = true → ∀ b, b ≠ s → ∀ j, p (e.symm (b,j)) u = 0) := by
  rw [ge_head, Sb.mem_head]
  simp only [mem_half, group, ge_along, IsoA.symm_hom, Mor.mem_push]
  constructor
  · rintro ⟨w, ⟨y, ⟨u,h,rfl⟩,rfl,d⟩,l,t⟩
    simp only [unpack_apply] at l t
    exact ⟨u,h,t,l, fun a b m j => by rw [← unpack_apply, d a b m]; simp⟩
  · rintro ⟨u,h,t,l,d⟩
    refine ⟨_, ⟨_, ⟨u,h,rfl⟩, rfl, fun a b m => el_ext fun j => ?_⟩, ?_, ?_⟩
    all_goals simp [unpack_apply, t]
    · exact d a b m j
    · exact l

theorem half_head (o : LinearOrder Z) (tight s) :
    ∃ q : LinearOrder Y, ∀ z, ((F.group e).half tight s).head o z =
      F.head q (e.symm (s,z)) := by
  let key (b : Bool) := if b = s then !tight else tight
  have kinj : Function.Injective key := by
    rintro (_|_) (_|_) <;> cases s <;> cases tight <;> simp [key]
  have kinj' : Function.Injective (Prod.map key (id : Z → Z)) := by
    rintro ⟨a,j⟩ ⟨b,k⟩; simp [kinj.eq_iff]

  let q := LinearOrder.lift' (toLex ∘ Prod.map key id ∘ e)
    (toLex.injective.comp (kinj'.comp e.injective))
  refine ⟨q, fun z => ?_⟩
  have cmp (b : Bool) (j : Z) : q.lt (e.symm (s,z)) (e.symm (b,j)) ↔
      if b = s then z < j else tight = true := by
    change toLex (Prod.map key id (e _)) < toLex (Prod.map key id (e _)) ↔ _
    by_cases h : b = s <;> cases tight <;> simp [Prod.Lex.lt_iff, h, key]
  ext k x
  rw [mem_half_head, ge_head, Sb.mem_head]
  constructor
  · rintro ⟨u,h,t,l,d⟩
    refine ⟨u,h,fun y m => ?_, t⟩
    obtain ⟨⟨b,j⟩,rfl⟩ := e.symm.surjective y
    rw [cmp] at m
    split at m
    · subst b; exact l j m
    · exact d m b ‹_› j
  · rintro ⟨u,h,v,t⟩
    exact ⟨u,h,t,fun j m => v _ ((cmp _ _).mpr (by simpa)),
      fun r b m j => v _ ((cmp _ _).mpr (by simpa [m]))⟩

variable [Measured A]

theorem gap_gather (G : NFlag n (Twin X)) :
    Law.Swap.gap G.gather = (∑ s, (G.half false s).tr) - G.tr := by
  simp only [Law.Swap.gap, project_gather, sb_roll_top]
  simp only [gather, Twin.mass_stack, tr, mass_sb]
  rw [← Fin.sum_univ_eq_sum_range]

theorem sum_tr_head_rows (o : LinearOrder Y) :
    ∑ y, (F.head o y).tr = F.tr := by
  rw [← tr_direct_rows, ← grade, tr_grade]

omit [Measured A] in
private theorem upper (s) (o : LinearOrder Z) (q : LinearOrder Y)
    (h : StrictMono (fun z => e.symm (s,z))) (z) (k) :
    (F.head q (e.symm (s,z))).ge k ≤ (((F.group e).half false s).head o z).ge k := by
  intro x
  rw [mem_half_head, ge_head, Sb.mem_head]
  rintro ⟨u,l,v,t⟩
  exact ⟨u,l,t,fun j m => v _ (h m), by simp⟩

theorem head_charge (q q' : LinearOrder Y)
    (same : ∀ y y', (e y).1 = (e y').1 → q.lt y y' → q'.lt y y') :
    ∑ y, (F.head q y).d1 (F.head q' y) ≤
      2 * Law.Swap.gap (F.group e).gather := by
  let o (s : Bool) := @LinearOrder.lift' Z Y q (fun z => e.symm (s,z))
    (fun _ _ h => (Prod.mk.inj (e.symm.injective h)).2)
  let up s := ((F.group e).half false s).head (o s)
  let M y := (up (e y).1 (e y).2).tr
  have m : ∑ y, M y = ∑ s, ((F.group e).half false s).tr := by
    unfold M
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, up, sum_tr_head_rows]
  calc
    _ ≤ ∑ y, ((M y - (F.head q y).tr) + (M y - (F.head q' y).tr)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      obtain ⟨⟨s,z⟩,rfl⟩ := e.symm.surjective y
      unfold M
      rw [e.apply_symm_apply]
      refine (d1_triangle _ (up s z) _).trans_eq ?_
      rw [d1_comm (up ..), d1_of_le, d1_of_le]
      · exact F.upper e s _ q' (fun _ _ h => same _ _ (by simp) h) z
      · exact F.upper e s _ q (fun _ _ h => h) z
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, m,
        sum_tr_head_rows, sum_tr_head_rows, gap_gather, group, tr_along_iso]
      ring

omit [Measured A] [Abel A] in
theorem group_diag (x : Y → Mor X X) :
    bipro.map x ≫ₐ (copies.packProd X e).inv =
      (copies.packProd X e).inv ≫ₐ
        bipro.map (fun s => bipro.map (fun z => x (e.symm (s,z)))) := by
  refine bipro.ext_in fun s => bipro.ext_in fun z => ?_
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (bipro.map (fun _ : Bool => _)), bipro.map_proj, Mor.seq_assoc, bipro.map_proj,
      ← copies.pack_project e, IsoA.inv_hom_seq, bipro.map_proj,
      ← Mor.seq_assoc (proj _ s), ← copies.pack_project e]
  simp

theorem gap_group_along (u : Y → IsoA X X) :
    Law.Swap.gap ((F.along (bipro.iso u)).group e).gather =
      Law.Swap.gap (F.group e).gather := by
  let v s := bipro.iso (fun z => u (e.symm (s,z)))
  have sq : (bipro.iso u).trans (copies.packProd X e).symm =
      (copies.packProd X e).symm.trans (bipro.iso v) :=
    IsoA.ext (group_diag e (fun y => (u y).hom))
  rw [group, along_seq, sq, ← along_seq, ← group]
  simp only [gather, Twin.gap_stack]
  exact Finset.sum_congr rfl fun _ _ => Twin.gap_move _ v

end OAI.NumberTheory.Langlands.NFlag
