module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Basic cut calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac


variable {N : Ac} [Tensor N]
variable {C : Ac} [Abel C] [Measured C]
variable (G : Palet N C) {X Y Z : N}

/-! ### Size -/

theorem size_nonneg (A : G.Cut X) : 0 ≤ G.size A := (len C).sb_nonneg A

theorem size_strictMono : StrictMono (G.size (X := X)) :=
  (len_faithful C).sb_strictMono _

theorem size_mono : Monotone (G.size (X := X)) := G.size_strictMono.monotone

theorem size_eq {A B : G.Cut X} (h : A ≤ B) (he : G.size A = G.size B) :
    A = B := (len_faithful C).sb_eq h he

@[simp] theorem size_bot : G.size (⊥ : G.Cut X) = 0 := (len C).sb_bot _

theorem modular (A B : G.Cut X) :
    G.size (A ⊔ B) + G.size (A ⊓ B) = G.size A + G.size B :=
  (len C).modular A B

/-! ### Map -/

@[simp] theorem map_aid (A : G.Cut X) : G.map (aid X) A = A := by simp [map]

theorem map_seq (f : Mor X Y) (g : Mor Y Z) (A : G.Cut X) :
    G.map (f ≫ₐ g) A = G.map g (G.map f A) := by simp [map, Mor.seq_push]

section

variable (f : Mor X Y)

theorem map_le {A : G.Cut X} {B : G.Cut Y} :
    G.map f A ≤ B ↔ A ≤ G.comap f B := (G.ev.map f).push_le_iff

theorem map_mono : Monotone (G.map f) := (G.ev.map f).push_mono

theorem comap_mono : Monotone (G.comap f) := (G.ev.map f).pull_mono

theorem map_sup (A B : G.Cut X) :
    G.map f (A ⊔ B) = G.map f A ⊔ G.map f B := Mor.push_sup ..

@[simp] theorem map_bot : G.map f ⊥ = ⊥ := Mor.push_bot ..

theorem map_inf_comap (A : G.Cut X) (B : G.Cut Y) :
    G.map f (A ⊓ G.comap f B) = G.map f A ⊓ B := Mor.push_inf_pull ..

theorem comap_sup_map (A : G.Cut X) (B : G.Cut Y) :
    G.comap f (G.map f A ⊔ B) = A ⊔ G.comap f B := Mor.pull_sup_push ..

theorem map_size_le (A : G.Cut X) : G.size (G.map f A) ≤ G.size A :=
  (len C).sb_push_le ..

variable {f}

theorem map_size_iso (hf : f.IsIso) (A : G.Cut X) : G.size (G.map f A) = G.size A :=
  (len C).sb_push_monic (G.ev.map_isIso hf).monic A

theorem map_top (hf : f.IsIso) : G.map f ⊤ = ⊤ := by
  rw [map, Mor.push_top, (G.ev.map_isIso hf).epic.range]

@[simp] theorem map_hom_inv (e : IsoA X Y) (A : G.Cut X) :
    G.map e.inv (G.map e.hom A) = A := by rw [← G.map_seq, e.hom_inv, map_aid]

@[simp] theorem map_inv_hom (e : IsoA X Y) (B : G.Cut Y) :
    G.map e.hom (G.map e.inv B) = B := G.map_hom_inv e.symm B

theorem map_iso_le (hf : f.IsIso) {A A' : G.Cut X} :
    G.map f A ≤ G.map f A' ↔ A ≤ A' :=
  (G.ev.map_isIso hf).monic.push_le_push

end

/-! ### Cost -/

section

variable (A : G.Cut X) (f : Mor X Y) (B : G.Cut Y)

theorem cost_nonneg : 0 ≤ G.cost A f B :=
  sub_nonneg.mpr (G.size_mono le_sup_right)

theorem cost_map :
    G.cost A f B = G.size (G.map f A) - G.size (G.map f A ⊓ B) := by
  unfold cost
  linarith [G.modular (G.map f A) B]

theorem cost_comap :
    G.cost A f B = G.size A - G.size (A ⊓ G.comap f B) := by
  have eq (D : G.Cut X) :
      G.size (G.map f D) + G.size (D ⊓ G.comap f ⊥) = G.size D := by
    rw [comap, Mor.pull_bot]
    exact (len C).sb_push_add ..
  rw [G.cost_map, ← G.map_inf_comap, ← eq (A ⊓ _), inf_assoc, ← eq A,
    inf_eq_right.mpr (G.comap_mono f bot_le), add_sub_add_right_eq_sub]

theorem cost_le : G.cost A f B ≤ G.size A := by
  rw [G.cost_comap]
  exact sub_le_self _ (G.size_nonneg _)

theorem cost_eq_zero : G.cost A f B = 0 ↔ G.map f A ≤ B := by
  rw [cost, sub_eq_zero]
  exact ⟨fun h => sup_eq_right.mp (G.size_eq le_sup_right h.symm).symm,
    fun h => by rw [sup_eq_right.mpr h]⟩

theorem cost_seq (g : Mor Y Z) (D : G.Cut Z) :
    G.cost A (f ≫ₐ g) D = G.cost (G.map f A) g D := by
  rw [cost, cost, map_seq]

theorem cost_rank :
    G.cost A f B = (len C).rk (A.incl ≫ₐ G.ev.map f ≫ₐ B.proj) := by
  rw [Length.rk, ← Mor.seq_assoc, Mor.range_seq, Mor.range_seq, Sb.range_incl,
    G.cost_map]
  have h := (len C).sb_push_add B.proj (G.map f A)
  rw [Sb.ker_proj] at h
  exact sub_eq_iff_eq_add.mpr h.symm

variable {A B}

theorem cost_mono {A' : G.Cut X} {B' : G.Cut Y} (ha : A ≤ A') (hb : B ≤ B') :
    G.cost A f B' ≤ G.cost A' f B :=
  calc
    _ ≤ G.cost A' f B' :=
      sub_le_sub (G.size_mono (sup_le_sup (G.map_mono f ha) le_rfl)) le_rfl
    _ ≤ _ := by
      rw [G.cost_map, G.cost_map]
      exact sub_le_sub le_rfl (G.size_mono (inf_le_inf le_rfl hb))

theorem cost_loss {A' : G.Cut X} {B' : G.Cut Y} (ha : A' ≤ A) (hb : B ≤ B') :
    G.cost A f B ≤ G.cost A' f B' +
      (G.size A - G.size A') + (G.size B' - G.size B) := by
  have s : G.cost A f B ≤ G.cost A f B' + (G.size B' - G.size B) := by
    unfold cost
    linarith [G.size_mono (sup_le_sup (le_refl (G.map f A)) hb)]
  apply s.trans
  rw [G.cost_comap, G.cost_comap]
  linarith [G.size_mono (inf_le_inf ha (le_refl (G.comap f B')))]

theorem cost_hall {U : G.Cut X} {V : G.Cut Y} (hu : U ≤ A) (hv : B ≤ V)
    (h : G.map f U ≤ V) :
    G.cost A f B ≤ G.size A - G.size U + (G.size V - G.size B) := by
  apply (G.cost_loss f hu hv).trans
  rw [(G.cost_eq_zero ..).mpr h, zero_add]

variable {f}

/-! ### Carrying cuts -/

variable {D : G.Cut Z} {g : Mor Y Z}

theorem leads_top (A : G.Cut X) (f : Mor X Y) : G.Leads A f ⊤ := le_top

theorem moves_aid (A : G.Cut X) : G.Moves A (aid X) A := ⟨.aid _, G.map_aid _⟩

theorem moves_top (hf : f.IsIso) : G.Moves ⊤ f ⊤ := ⟨hf, G.map_top hf⟩

theorem moves_map (A : G.Cut X) (hf : f.IsIso) : G.Moves A f (G.map f A) := ⟨hf, rfl⟩

variable {G}

theorem Moves.leads (h : G.Moves A f B) : G.Leads A f B := h.eq.le

theorem Leads.mono {A' : G.Cut X} {B' : G.Cut Y} (h : G.Leads A f B)
    (ha : A' ≤ A) (hb : B ≤ B') : G.Leads A' f B' :=
  (G.map_mono f ha).trans (le_trans h hb)

theorem Leads.seq (hf : G.Leads A f B) (hg : G.Leads B g D) :
    G.Leads A (f ≫ₐ g) D := by
  rw [Leads, map_seq]
  exact (G.map_mono g hf).trans hg

theorem Moves.seq (hf : G.Moves A f B) (hg : G.Moves B g D) :
    G.Moves A (f ≫ₐ g) D :=
  ⟨hf.iso.seq hg.iso, by rw [map_seq, hf.eq, hg.eq]⟩

theorem Moves.inv {e : IsoA X Y} (h : G.Moves A e.hom B) : G.Moves B e.inv A :=
  ⟨e.inv_isIso, by rw [← h.eq, map_hom_inv]⟩

theorem Moves.size (h : G.Moves A f B) : G.size B = G.size A := by
  rw [← h.eq, map_size_iso G h.iso]

theorem Moves.le {A' : G.Cut X} {B' : G.Cut Y}
    (h : G.Moves A f B) (h' : G.Moves A' f B') : B ≤ B' ↔ A ≤ A' := by
  rw [← h.eq, ← h'.eq, G.map_iso_le h.iso]

theorem Moves.cost_pre (h : G.Moves A f B) (g : Mor Y Z) (D : G.Cut Z) :
    G.cost A (f ≫ₐ g) D = G.cost B g D := by rw [cost_seq, h.eq]

theorem Moves.cost_post (h : G.Moves B g D) (A : G.Cut X) (f : Mor X Y) :
    G.cost A (f ≫ₐ g) D = G.cost A f B := by
  rw [← h.eq, cost, map_seq, ← map_sup, map_size_iso G h.iso, map_size_iso G h.iso, cost]

theorem Moves.cost {X' Y' : N} {A' : G.Cut X'} {B' : G.Cut Y'} {f' : Mor X' Y'}
    {s : Mor X X'} {t : Mor Y Y'}
    (hs : G.Moves A s A') (ht : G.Moves B t B') (sq : f ≫ₐ t = s ≫ₐ f') :
    G.cost A f B = G.cost A' f' B' := by rw [← ht.cost_post, sq, hs.cost_pre]

theorem Moves.word {X' Y' : N} {A' : G.Cut X'} {B' : G.Cut Y'} {f' : Mor X' Y'}
    {s : Mor X X'} {t : Mor Y Y'}
    (hs : G.Moves A s A') (ht : G.Moves B t B') (hf : G.Leads A f B)
    (sq : f ≫ₐ t = s ≫ₐ f') : G.Leads A' f' B' := by
  rw [Leads, ← G.cost_eq_zero, ← hs.cost ht sq, G.cost_eq_zero]
  exact hf

end

/-! ### Spectator -/

variable (A : G.Cut X) (B : G.Cut Y) {X' Y' : N}

theorem size_top : G.size (⊤ : G.Cut X) = G.W * G.rank X :=
  ((len C).sb_top _).trans (G.len_ev X)

theorem size_wr (E : N) : G.size (G.wr A E) = G.size A * G.rank E := G.sz ..

theorem wr_sup (A' : G.Cut X) (E : N) :
    G.wr (A ⊔ A') E = G.wr A E ⊔ G.wr A' E := G.sup ..

@[simp] theorem wr_top : G.wr (⊤ : G.Cut X) Y = ⊤ := by
  refine G.size_eq le_top ?_
  rw [size_wr, size_top, size_top, G.isRank.tensor, mul_assoc]

@[simp] theorem wr_bot : G.wr (⊥ : G.Cut X) Y = ⊥ :=
  (G.size_eq bot_le (by rw [size_wr, size_bot, size_bot, zero_mul])).symm

theorem wr_mono {A A' : G.Cut X} (ha : A ≤ A') : G.wr A Y ≤ G.wr A' Y :=
  sup_eq_right.mp (by rw [← wr_sup, sup_eq_right.mpr ha])

theorem map_wr (f : Mor X X') :
    G.map (f ▷ₐ Y) (G.wr A Y) = G.wr (G.map f A) Y := G.push ..

theorem assoc_wr_wr (Y Z : N) :
    G.Moves (G.wr (G.wr A Y) Z) (tAssoc X Y Z).hom (G.wr A (Y ⊗ₒ Z)) :=
  ⟨(tAssoc ..).hom_isIso, G.assoc A Y Z⟩

theorem wl_leads_wr (g : Mor Y Y') : G.Leads (G.wr A Y) (X ◁ₐ g) (G.wr A Y') :=
  G.post ..

theorem wl_wr {g : Mor Y Y'} (hg : g.IsIso) :
    G.Moves (G.wr A Y) (X ◁ₐ g) (G.wr A Y') := by
  have hi := (tLeft X).map_isIso hg
  refine ⟨hi, G.size_eq (G.wl_leads_wr A g) ?_⟩
  change (X ◁ₐ g).IsIso at hi
  rw [map_size_iso G hi, size_wr, size_wr, G.isRank.iso hg.iso]

theorem Leads.wr {G : Palet N C} {A : G.Cut X} {A' : G.Cut X'} {f : Mor X X'}
    (hf : G.Leads A f A') (Y : N) :
    G.Leads (G.wr A Y) (f ▷ₐ Y) (G.wr A' Y) := by
  rw [Leads, map_wr]; exact G.wr_mono hf

theorem Moves.wr {G : Palet N C} {A : G.Cut X} {A' : G.Cut X'} {f : Mor X X'}
    (hf : G.Moves A f A') (Y : N) :
    G.Moves (G.wr A Y) (f ▷ₐ Y) (G.wr A' Y) :=
  ⟨(tRight Y).map_isIso hf.iso, by rw [map_wr, hf.eq]⟩

theorem cost_wr (f : Mor X Y) (E : N) :
    G.cost (G.wr A E) (f ▷ₐ E) (G.wr B E) = G.cost A f B * G.rank E := by
  rw [cost, map_wr, ← wr_sup, size_wr, size_wr, cost, sub_mul]

theorem wr_inf (A' : G.Cut X) (E : N) :
    G.wr (A ⊓ A') E = G.wr A E ⊓ G.wr A' E := by
  apply G.size_eq (le_inf (G.wr_mono inf_le_left) (G.wr_mono inf_le_right))
  apply add_left_cancel (a := G.size (G.wr A E ⊔ G.wr A' E))
  rw [G.modular, ← wr_sup]
  simp only [size_wr, ← add_mul, G.modular]

theorem wr_le {E : N} (he : 0 < G.rank E) {A A' : G.Cut X} :
    G.wr A E ≤ G.wr A' E ↔ A ≤ A' := by
  refine ⟨fun h => sup_eq_right.mp (G.size_eq le_sup_right ?_).symm, fun h => G.wr_mono h⟩
  apply mul_right_cancel₀ he.ne'
  rw [← size_wr, ← size_wr, wr_sup, sup_eq_right.mpr h]

theorem comap_wr (f : Mor X Y) (E : N) :
    G.wr (G.comap f B) E = G.comap (f ▷ₐ E) (G.wr B E) := by
  apply G.size_eq
  · rw [← map_le, map_wr]
    exact G.wr_mono ((G.map_le f).mpr le_rfl)
  · have h := G.cost_wr ⊤ B f E
    rw [wr_top, G.cost_comap, G.cost_comap, top_inf_eq, top_inf_eq,
      sub_mul, ← size_wr, ← size_wr, wr_top] at h
    exact (sub_right_injective h).symm

theorem runit :
    G.Moves (G.wr A (tUnit N)) (tRUnit X).hom A := by
  refine ⟨(tRUnit X).hom_isIso, ?_⟩
  have he : 0 < G.rank (tUnit N) := G.unit_rank ▸ zero_lt_one
  have eq : G.wr (G.map (tRUnit X).hom (G.wr A (tUnit N))) (tUnit N) =
      G.wr A (tUnit N) := by
    rw [← map_wr, ← tTriangle]
    exact ((G.assoc_wr_wr ..).seq (G.wl_wr A (tLUnit _).hom_isIso)).eq
  exact le_antisymm ((G.wr_le he).mp eq.le) ((G.wr_le he).mp eq.ge)

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
