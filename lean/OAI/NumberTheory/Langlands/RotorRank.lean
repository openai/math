module

public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Block triangular rank

Used to assess insertions after peeling a tower. We allow arbitrary codecs
to represent the blocks, avoiding repeated dependent choices of biproducts.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C]

/-- In the given direct sum coordinates, let `f = (b,c;0,a)`. -/
theorem Length.triangular (ℓ : Length C ℝ)
    {X U P Y V Q : C} (f : Mor X Y) (b : Mor U V) (a : Mor P Q) (c : Mor P V)
    {p : Mor X U} {q : Mor X P} {s : Mor Y V} {t : Mor Y Q}
    (hx : (bip.lift p q).IsIso) (hy : (bip.lift s t).IsIso)
    (hs : f ≫ₐ s = p ≫ₐ b + q ≫ₐ c)
    (ht : f ≫ₐ t = q ≫ₐ a) :
    p.push f.ker = b.pull (c.push a.ker) ∧
      ℓ.rk f = ℓ.rk a + ℓ.sb (b.range ⊔ c.push a.ker) := by
  have get (u : El U) (v : El P) : ∃ x, p x = u ∧ q x = v := by
    obtain ⟨x, h⟩ := hx.epic (bip.pair u v)
    refine ⟨x, ?_, ?_⟩
    · simpa using congrArg (fun z => bip.fst.act z) h
    · simpa using congrArg (fun z => bip.snd.act z) h
  have detect (y : El Y) (h : s y = 0) (k : t y = 0) : y = 0 :=
    hy.monic (by simp [h, k])
  have hs (x) : s (f x) = b (p x) + c (q x) := by
    rw [← Mor.seq_apply, hs, Mor.add_apply, Mor.seq_apply, Mor.seq_apply]
  have ht (x) : t (f x) = a (q x) := by rw [← Mor.seq_apply, ht, Mor.seq_apply]
  constructor
  · apply Sb.ext
    intro u
    constructor
    · rintro ⟨x, (h : f x = 0), rfl⟩
      refine ⟨-q x, Mor.mem_ker.mpr ?_, ?_⟩
      · rw [Mor.map_neg, ← ht, h, Mor.map_zero, neg_zero]
      · rw [Mor.map_neg, neg_eq_iff_add_eq_zero, add_comm, ← hs, h, Mor.map_zero]
    · rintro ⟨v, (hv : a v = 0), he⟩
      obtain ⟨x, hu, hx⟩ := get u (-v)
      refine ⟨x, detect _ ?_ ?_, hu⟩
      · rw [hs, hu, hx, Mor.map_neg, he, add_neg_cancel]
      · rw [ht, hx, Mor.map_neg, hv, neg_zero]
  have ht' : t.push f.range = a.range := by
    apply Sb.ext
    intro z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, (ht x).symm⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨x, _, rfl⟩ := get 0 v
      exact ⟨_, ⟨x, rfl⟩, ht x⟩
  have hs' : s.push (f.range ⊓ t.ker) = b.range ⊔ c.push a.ker := by
    apply Sb.ext
    intro z
    constructor
    · rintro ⟨_, ⟨⟨x, rfl⟩, h⟩, rfl⟩
      exact ⟨_, ⟨p x, rfl⟩, _, ⟨q x, (ht x).symm.trans h, rfl⟩, (hs x).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, h, rfl⟩, rfl⟩
      obtain ⟨x, rfl, rfl⟩ := get u v
      exact ⟨_, ⟨⟨x, rfl⟩, (ht x).trans h⟩, hs x⟩
  have hout : f.range ⊓ t.ker ⊓ s.ker = ⊥ :=
    le_bot_iff.mp fun y h => detect y h.2 h.1.2
  rw [Length.rk, ← ℓ.sb_push_add t, ← ℓ.sb_push_add s (f.range ⊓ _),
    ht', hs', hout, ℓ.sb_bot, add_zero]
  rfl

open bip in
/-- Compute the rank given any arrows presenting the kernel and cokernel. -/
theorem Length.rk_lower (ℓ : Length C ℝ) {U V P Q X Z : C}
    (a : Mor U V) (b : Mor P Q) (c : Mor U Q)
    (i : Mor X U) (j : Mor Q Z)
    (hi : i.range = a.ker) (hj : j.ker = b.range) :
    ℓ.rk (lower a b c) = ℓ.rk a + ℓ.rk b + ℓ.rk (i ≫ₐ c ≫ₐ j) := by
  have sw (M N : C) : (lift snd fst : Mor (Langlands.bip M N) _).IsIso := (swap M N).hom_isIso
  have hs : lower a b c ≫ₐ snd = snd ≫ₐ b + fst ≫ₐ c := by
    apply ext_out <;> simp [lower, Mor.seq_add]
  have ht : lower a b c ≫ₐ fst = fst ≫ₐ a := by
    apply ext_out <;> simp [lower]
  rw [(ℓ.triangular _ b a c (sw ..) (sw ..) hs ht).2]
  rw [← ℓ.sb_push_add j, hj, inf_eq_right.mpr le_sup_left, Mor.push_sup]
  have hz : j.push b.range = ⊥ := by rw [← hj, Mor.push_ker]
  rw [hz, bot_sup_eq, ← hi, ← Mor.range_seq, ← Mor.range_seq, Mor.seq_assoc, add_assoc]
  exact congrArg (_ + ·) (add_comm _ _)

end OAI.NumberTheory.Langlands

/-!
# Manipulating insertions
-/

namespace OAI.NumberTheory.Langlands.SemiAct

open scoped Ac

variable {N C : Ac} [Tensor N]
variable (S : SemiAct C N) {X X' Z Z' : C} {Y A B E U : N}

theorem iwl_seq (X : C) (f : Mor A B) (g : Mor B E) :
    S.map (aid X) (f ≫ₐ g) = S.map (aid X) f ≫ₐ S.map (aid X) g := (S.left X).map_seq ..

theorem iwr_seq (f : Mor X Z) (g : Mor Z X') (B : N) :
    S.map (f ≫ₐ g) (aid B) = S.map f (aid B) ≫ₐ S.map g (aid B) := (S.right B).map_seq ..

theorem iwr_slide (f : Mor X Z) (g : Mor A B) :
    S.map f (aid A) ≫ₐ S.map (aid Z) g = S.map (aid X) g ≫ₐ S.map f (aid B) := by
  simp only [← S.map_seq, Mor.aid_seq, Mor.seq_aid]

theorem iwr_assoc (f : Mor X Z) (A B : N) :
    S.map (S.map f (aid A)) (aid B) ≫ₐ (S.assoc ..).hom =
      (S.assoc ..).hom ≫ₐ S.map f (aid (A ⊗ₒ B)) := by
  rw [S.assoc_nat, tMap_aid]

theorem iwr_assoc_inv (f : Mor X Z) (A B : N) :
    S.map f (aid (A ⊗ₒ B)) ≫ₐ (S.assoc ..).inv =
      (S.assoc ..).inv ≫ₐ S.map (S.map f (aid A)) (aid B) := by
  apply (S.assoc X A B).hom_isIso.cancel_left.mp
  rw [← raₐ% iwr_assoc]
  simp

theorem iwl_assoc (X : C) (E : N) (g : Mor A B) :
    S.map (aid (S X E)) g ≫ₐ (S.assoc ..).hom =
      (S.assoc ..).hom ≫ₐ S.map (aid X) (E ◁ₐ g) := by
  rw [← S.assoc_nat, S.map_aid]

variable (g : Mor A (Y ⊗ₒ B)) (f : Mor (S X Y) Z)

theorem insert_pre (p : Mor E A) :
    S.insert (p ≫ₐ g) f = S.map (aid X) p ≫ₐ S.insert g f := by
  rw [insert, insert, iwl_seq, Mor.seq_assoc]

theorem insert_post (q : Mor B E) :
    S.insert (g ≫ₐ Y ◁ₐ q) f = S.insert g f ≫ₐ S.map (aid Z) q := by
  rw [insert, insert, iwl_seq]
  have h : S.map (aid X) (Y ◁ₐ q) ≫ₐ (S.assoc ..).inv =
      (S.assoc ..).inv ≫ₐ S.map (aid (S X Y)) q := by
    apply (S.assoc X Y B).hom_isIso.cancel_left.mp
    rw [← raₐ% iwl_assoc]
    simp
  simp only [Mor.seq_assoc]
  rw [raₐ% h, iwr_slide S f q]

theorem insert_comp (p : Mor X' X) (q : Mor Z Z') :
    S.insert g (S.map p (aid Y) ≫ₐ f ≫ₐ q) =
      S.map p (aid A) ≫ₐ S.insert g f ≫ₐ S.map q (aid B) := by
  simp only [insert, iwr_seq, Mor.seq_assoc]
  rw [raₐ% iwr_slide S p, raₐ% iwr_assoc_inv]

theorem insert_add (g' : Mor A (Y ⊗ₒ B)) :
    S.insert (g + g') f = S.insert g f + S.insert g' f := by
  rw [insert, insert, insert, S.map_add, Mor.add_seq]

variable {S} (h : S.Coherent)
include h
theorem ipenta (X : C) (Y B E : N) :
    S.map (S.assoc X Y B).inv (aid E) ≫ₐ (S.assoc ..).hom =
      (S.assoc ..).hom ≫ₐ S.map (aid X) (tAssoc Y B E).hom ≫ₐ (S.assoc ..).inv := by
  apply (S.assoc X Y (B ⊗ₒ E)).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  rw [← h.pentagon, ← raₐ% iwr_seq, IsoA.inv_hom, S.map_aid, Mor.aid_seq]

theorem insert_extend (E : N) :
    S.map (S.insert g f) (aid E) ≫ₐ (S.assoc ..).hom =
      (S.assoc ..).hom ≫ₐ S.insert (g ▷ₐ E ≫ₐ (tAssoc ..).hom) f := by
  simp only [insert, iwr_seq, iwl_seq, Mor.seq_assoc]
  rw [iwr_assoc, raₐ% ipenta h, raₐ% S.assoc_nat]

theorem ipenta' (X : C) (E U B : N) :
    (S.assoc ..).hom ≫ₐ S.map (aid X) (tAssoc E U B).inv =
      (S.assoc ..).inv ≫ₐ S.map (S.assoc X E U).hom (aid B) ≫ₐ (S.assoc ..).hom := by
  apply (S.assoc (S X E) U B).hom_isIso.cancel_left.mp
  rw [← raₐ% h.pentagon, ← iwl_seq, IsoA.hom_inv, S.map_aid, Mor.seq_aid, IsoA.hom_inv_seq]

theorem insert_nested {F : N} (g : Mor A (U ⊗ₒ B)) (k : Mor (E ⊗ₒ U) (Y ⊗ₒ F)) :
    S.insert g ((S.assoc ..).hom ≫ₐ S.insert k f) ≫ₐ (S.assoc ..).hom =
      (S.assoc ..).hom ≫ₐ S.insert
        (E ◁ₐ g ≫ₐ (tAssoc ..).inv ≫ₐ k ▷ₐ B ≫ₐ (tAssoc ..).hom) f := by
  rw [insert, Mor.seq_assoc, Mor.seq_assoc, iwr_seq, Mor.seq_assoc, S.insert_extend]
  · rw [insert_pre (p := E ◁ₐ g), insert_pre (p := (tAssoc ..).inv),
      ← raₐ% iwl_assoc, raₐ% ipenta' h]
  · exact h

omit h in
theorem swap_ext (E : N) :
    E ◁ₐ g ≫ₐ (tAssoc ..).inv ≫ₐ (tBraid ..).hom ▷ₐ B ≫ₐ (tAssoc ..).hom =
      (tBraid ..).hom ≫ₐ (g ▷ₐ E ≫ₐ (tAssoc ..).hom) ≫ₐ Y ◁ₐ (tBraid ..).hom := by
  have nat : (tBraid ..).hom ≫ₐ g ▷ₐ E = E ◁ₐ g ≫ₐ (tBraid ..).hom := by rw [tBraid_nat]
  rw [Mor.seq_assoc (g ▷ₐ E), raₐ% nat]
  congr 1
  apply (tAssoc E Y B).hom_isIso.cancel_left.mp
  rw [raₐ% tHexagon, ← wl_seq, tSymmetry, tMap_aid, Mor.seq_aid, IsoA.hom_inv_seq]

theorem insert_carried (E : N) :
    S.insert g (S.carried f E) ≫ₐ (S.assoc ..).hom =
      (S.assoc ..).hom ≫ₐ S.map (aid X) (tBraid ..).hom ≫ₐ
      (S.assoc ..).inv ≫ₐ S.map (S.insert g f) (aid E) ≫ₐ
      (S.assoc ..).hom ≫ₐ S.map (aid Z) (tBraid ..).hom := by
  rw [carried, insert_nested, swap_ext, insert_pre, insert_post, raₐ% S.insert_extend,
    IsoA.inv_hom_seq]
  all_goals exact h

end OAI.NumberTheory.Langlands.SemiAct

/-!
# Ranks after insertion; Hall upper bound
-/

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C]
variable {r : N → ℝ} {ℓ : Length C ℝ} {S : SemiAct C N}
variable {X X' Z Z' : C} {Y A B : N}

theorem Length.rk_le_gate (ℓ : Length C ℝ) {f : Mor X Z}
    {U : Sb X} {V : Sb Z} (h : f.push U ≤ V) :
    ℓ.rk f ≤ ℓ X - ℓ.sb U + ℓ.sb V := by
  linarith [ℓ.sb_push_add f U, ℓ.sb_mono h, ℓ.ker_add_rk f,
    ℓ.sb_mono (inf_le_right (a := U) (b := f.ker))]

namespace SemiAct

theorem Hall.insert (g : Mor A (Y ⊗ₒ B)) {f : Mor (S X Y) Z}
    {U : Sb X} {V : Sb Z} (h : S.Hall f U V) :
    (S.insert g f).push ((S.right A).sub U) ≤ (S.right B).sub V := by
  have p := S.insert_comp g f U.incl (aid _)
  simp only [Mor.seq_aid, BiAF.map_aid] at p
  rw [AF.sub, ← Mor.range_seq]
  change (S.map U.incl (aid A) ≫ₐ _).range ≤ _
  rw [← p, SemiAct.insert, ← Mor.seq_assoc]
  refine (Mor.range_seq_le ..).trans ((S.right B).map_range_le_sub ?_)
  rw [Mor.range_seq]
  exact h

namespace RotorSpec

variable (σ : S.RotorSpec r ℓ)
include σ

theorem sb_sub (U : Sb X) (A : N) : ℓ.sb ((S.right A).sub U) = ℓ.sb U * r A :=
  (ℓ.rk_monic ((σ.right_exact A).map_monic U.incl_monic)).trans (σ.len ..)

theorem rk_right (f : Mor X Z) (A : N) : ℓ.rk (S.map f (aid A)) = ℓ.rk f * r A := by
  change ℓ.sb ((S.right A).map f).range = _
  rw [← (σ.right_exact A).sub_range, σ.sb_sub]
  rfl

variable (g : Mor A (Y ⊗ₒ B))

theorem rk_insert_carried (f : Mor (S X Y) Z) (E : N) :
    ℓ.rk (S.insert g (S.carried f E)) = ℓ.rk (S.insert g f) * r E := by
  rw [← ℓ.rk_seq_monic _ (S.assoc Z E B).hom_monic,
    S.insert_carried g f σ.coherent,
    ℓ.rk_epic_seq (S.assoc ..).hom_epic]
  have hx : (S.map (aid X) (tBraid E A).hom).IsIso :=
    (S.left X).map_isIso (tBraid ..).hom_isIso
  have hz : (S.map (aid Z) (tBraid B E).hom).IsIso :=
    (S.left Z).map_isIso (tBraid ..).hom_isIso
  rw [ℓ.rk_epic_seq hx.epic, ℓ.rk_epic_seq (S.assoc ..).inv_epic,
    ℓ.rk_seq_monic _ ((S.assoc ..).hom_monic.seq hz.monic), σ.rk_right]

theorem rk_le_hall {f : Mor (S X Y) Z}
    {U : Sb X} {V : Sb Z} (h : S.Hall f U V) :
    ℓ.rk (S.insert g f) ≤ (ℓ X - ℓ.sb U) * r A + ℓ.sb V * r B := by
  have t := ℓ.rk_le_gate (h.insert g)
  rw [σ.len, σ.sb_sub, σ.sb_sub, ← sub_mul] at t
  exact t

theorem rk_pencil (a : Mor X Z) (b : Mor X' Z') (f : Mor (S X Y) Z') :
    ℓ.rk (S.pencil g a b f) =
      ℓ.rk a * r A + ℓ.rk b * r B +
      ℓ.rk (S.insert g (S.map a.ker.incl (aid Y) ≫ₐ f ≫ₐ b.range.proj)) := by
  rw [insert_comp, ← σ.rk_right, ← σ.rk_right]
  apply ℓ.rk_lower
  · exact (σ.right_exact A).sub_ker a
  · change ((S.right B).map _).ker = ((S.right B).map _).range
    rw [← (σ.right_exact B).sub_ker, Sb.ker_proj, (σ.right_exact B).sub_range]

end RotorSpec
end SemiAct
end OAI.NumberTheory.Langlands
