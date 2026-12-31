module

public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Defs

@[expose] public section
noncomputable section

/-! # Realms: pair and triple stations -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open CategoryTheory Supply
open scoped Classical

variable {I : Type} {U : UFrame I}
variable {P N C : Type*} [Canvas P] [Preorder P] [Category* C]
variable {R : Realm U P N} {T : Tram N C}
variable {x y z : Stop U P N} {b c : P} {n : N}

namespace Realm

theorem Apt.in_time (h : R.Apt x) : R.time x.tempo :=
  h.time _ (Finset.mem_singleton_self _)

theorem Apt.active (h : R.Apt x) : R.Active {x.card} x.pal x.pal := by
  refine ⟨h.pal, le_rfl, ?_⟩
  intro a ha
  rw [Finset.mem_singleton.mp ha]
  exact Finset.Subset.refl _

theorem Link.card_ne (h : R.Link x y) : x.card ≠ y.card :=
  fun e => h.ne (congr_arg Card.name e)

theorem Tile.inc₁ (h : R.Tile x y n) :
    R.Inc {x.card} x.pal x.data {x.card, y.card} y.pal n :=
  ⟨h.src, h.station, by simp, h.pal, h.agree₁⟩

theorem Tile.inc₂ (h : R.Tile x y n) :
    R.Inc {y.card} y.pal y.data {x.card, y.card} y.pal n :=
  ⟨h.tgt, h.station, by simp, le_rfl, h.agree₂⟩

namespace Valid
variable (v : R.Valid)
include v

theorem has_station {d p} (h : R.Layout d p) : ∃ n, R.Station d p n := by
  simpa using v.extend h ∅

theorem has_stop {t} (pal : R.pal b) (time : R.time t) (k : ℕ) :
    ∃ n, R.Apt ⟨b, t, k, n⟩ := by
  let a : Card U := ⟨t, shape b, k⟩
  apply v.has_station (d := {a}) (p := b)
  refine ⟨pal, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp
  · simpa using v.tempo time
  · simp
  · simpa using (v.tempo time).separated
  · simpa using time
  · simp only [Finset.mem_singleton, forall_eq]
    exact ⟨b, pal, le_rfl, rfl⟩
  · exact ⟨a, Finset.mem_singleton_self _, rfl⟩

theorem shape_subset (h : R.Link x y) : x.face ⊆ y.face :=
  v.shape_mono h.src.pal h.tgt.pal h.pal

theorem active_of_le {d} {p : P} (act : R.Active d p c) (pb : R.pal b) (le : b ≤ c) :
    R.Active d p b :=
  ⟨pb, le.trans act.le, fun a ha => (v.shape_mono pb act.pal le).trans (act.covers a ha)⟩

theorem pair_active (h : R.Link x y) :
    R.Active {x.card, y.card} y.pal x.pal := by
  refine ⟨h.src.pal, h.pal, ?_⟩
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact Finset.Subset.refl _
  · exact v.shape_subset h

theorem tgt_active (h : R.Link x y) : R.Active {y.card} y.pal x.pal :=
  v.active_of_le h.tgt.active h.src.pal h.pal

private theorem cons {d p} (hx : R.Apt x) (g : R.Layout d p) (le : x.pal ≤ p)
    (edges : ∀ a ∈ d, ∃ y : Stop U P N, a = y.card ∧ R.Link x y) :
    R.Layout (insert x.card d) p := by
  refine ⟨g.pal, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha b hb e
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · rfl
    · obtain ⟨y,rfl,h⟩ := edges _ hb; exact (h.ne e).elim
    · obtain ⟨y,rfl,h⟩ := edges _ ha; exact (h.ne e.symm).elim
    exact g.valid.names ha hb e
  · rw [Finset.forall_mem_insert]
    exact ⟨v.tempo hx.in_time, g.valid.tempo⟩
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact .inl le_rfl
    · obtain ⟨y,rfl,h⟩ := edges _ hb; exact .inl ⟨h.step.1, v.shape_subset h⟩
    · obtain ⟨y,rfl,h⟩ := edges _ ha; exact .inr ⟨h.step.1, v.shape_subset h⟩
    exact g.valid.chain _ ha _ hb
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (v.tempo hx.in_time).separated
    · obtain ⟨y,rfl,h⟩ := edges _ hb
      refine (v.tempo hx.in_time).separated.trans ?_
      change _ ≤ y.tempo.regime.lo
      rcases h.step.1.2 with e | e
      · exact le_of_eq (congrArg Tick.lo e)
      · exact e.2.1
    · obtain ⟨y,rfl,h⟩ := edges _ ha; exact h.step.2
    exact g.valid.sep _ ha _ hb
  · rw [Finset.forall_mem_insert]
    exact ⟨hx.in_time, g.time⟩
  · rw [Finset.forall_mem_insert]
    exact ⟨⟨_, hx.pal, le, rfl⟩, g.small⟩
  · obtain ⟨a,ha,r⟩ := g.top
    exact ⟨a,Finset.mem_insert_of_mem ha,r⟩

theorem pair_layout (h : R.Link x y) :
    R.Layout {x.card, y.card} y.pal := by
  apply cons v h.src h.tgt.toLayout h.pal
  intro a ha
  exact ⟨y, Finset.mem_singleton.mp ha, h⟩

theorem has_tile (h : R.Link x y) : ∃ n, R.Tile x y n := by
  let a : Deck U × N := ⟨{x.card}, x.data⟩
  let b : Deck U × N := ⟨{y.card}, y.data⟩
  have dis : ¬ (a.1 ∩ b.1).Nonempty := by
    rintro ⟨w, hw⟩
    obtain ⟨e,f⟩ := Finset.mem_inter.mp hw
    exact h.card_ne ((Finset.mem_singleton.mp e).symm.trans (Finset.mem_singleton.mp f))
  obtain ⟨n,g,p⟩ := v.extend (v.pair_layout h) {a,b}
    (by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      exact ⟨⟨by simp [a], _, h.pal, h.src⟩, ⟨by simp [b], _, le_rfl, h.tgt⟩⟩)
    (by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      refine ⟨⟨fun _ => (v.equiv _).refl _, fun h => (dis h).elim⟩,
        ⟨?_, fun _ => (v.equiv _).refl _⟩⟩
      rw [Finset.inter_comm]
      exact fun h => (dis h).elim)
  exact ⟨n,h,g,p a (by simp), p b (by simp)⟩

theorem join_triangle {n₁ n₂ n₃} (h : R.Tile x y n₁) (k : R.Tile y z n₂) (l : R.Tile x z n₃) :
    ∃ d m,
      R.Inc {x.card, y.card} y.pal n₁ d z.pal m ∧
      R.Inc {y.card, z.card} z.pal n₂ d z.pal m ∧
      R.Inc {x.card, z.card} z.pal n₃ d z.pal m ∧
      R.Active d z.pal x.pal ∧
      (∀ a ∈ d, a.tempo ≤ z.tempo) := by
  let d : Deck U := {x.card, y.card, z.card}
  have hd : R.Layout d z.pal := by
    apply cons v h.src k.station.toLayout l.pal
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨_, rfl, h.toLink⟩, ⟨_, rfl, l.toLink⟩⟩
  let a : Deck U × N := ⟨{x.card, y.card}, n₁⟩
  let b : Deck U × N := ⟨{y.card, z.card}, n₂⟩
  let c : Deck U × N := ⟨{x.card, z.card}, n₃⟩
  have ab : a.1 ∩ b.1 = {y.card} := by
    ext i
    simp only [a,b,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    have := l.card_ne; grind only
  have bc : b.1 ∩ c.1 = {z.card} := by
    ext i
    simp only [b,c,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    have := h.card_ne; grind only
  have ac : a.1 ∩ c.1 = {x.card} := by
    ext i
    simp only [a,c,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    have := k.card_ne; grind only
  have sa : a.1 ⊆ d := by simp [a,d]
  have sb : b.1 ⊆ d := by simp [b,d]
  have sc : c.1 ⊆ d := by simp [c,d]
  obtain ⟨m,g,p⟩ := v.extend hd {a,b,c}
    (by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      exact ⟨⟨sa,_, k.pal,h.station⟩, ⟨sb,_,le_rfl,k.station⟩, ⟨sc,_,le_rfl,l.station⟩⟩)
    (by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      rw [Finset.inter_comm b.1 a.1, Finset.inter_comm c.1 a.1, Finset.inter_comm c.1 b.1,
        ab,bc,ac]
      have x' := (v.equiv _).trans ((v.equiv _).symm h.agree₁) l.agree₁
      have y' := (v.equiv _).trans ((v.equiv _).symm h.agree₂) k.agree₁
      have z' := (v.equiv _).trans ((v.equiv _).symm k.agree₂) l.agree₂
      exact
        ⟨⟨fun _ => (v.equiv _).refl _, fun _ => y', fun _ => x'⟩,
          ⟨fun _ => (v.equiv _).symm y', fun _ => (v.equiv _).refl _, fun _ => z'⟩,
          ⟨fun _ => (v.equiv _).symm x', fun _ => (v.equiv _).symm z', fun _ => (v.equiv _).refl _⟩⟩)
  refine ⟨d,m, ⟨h.station,g,sa,k.pal,p a (by simp)⟩,
    ⟨k.station,g,sb,le_rfl,p b (by simp)⟩, ⟨l.station,g,sc,le_rfl,p c (by simp)⟩,
    ⟨h.src.pal,l.pal,?_⟩, ?_⟩
  · simp only [Deck.Covers,d,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨Finset.Subset.refl _,v.shape_subset h.toLink, v.shape_subset l.toLink⟩
  · simp only [d,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨l.step.1,k.step.1,le_rfl⟩

end Valid
end Realm
end OAI.NumberTheory.Langlands.LatticeModifications.Travel

/-!
# Triangle lemma

Three chosen tiles fitting around a triangle of stops give a
commuting triangle (the lane names are then pairwise distinct).
To prove it, prepare on a joint deck extending all three tiles.
Run the whole triangle on one face (entering from it to recover
the desired triangle); now use compatibility of inclusions, with
inclusion from the last stop to the joint deck an isomorphism.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open CategoryTheory Supply
open scoped Classical

variable {I : Type} {U : UFrame I}
variable {P N C : Type*} [Canvas P] [Preorder P] [Category* C]
variable {R : Realm U P N} {T : Tram N C}
variable {x y z : Stop U P N} {b c : P} {n : N}

namespace Tram

/-- Direct arrow without face enlargement. -/
def along (T : Tram N C) (F : Face) (m m' n : N) : T.obj F m ⟶ T.obj F m' :=
  T.incl F m n ≫ T.back F m' n

omit [Preorder P] in
theorem direct_eq :
    T.direct x y n = T.along x.face x.data y.data n ≫ T.enter x.face y.face y.data :=
  (Category.assoc ..).symm

theorem back_eq {F : Face} {m : N} (h : IsIso (T.incl F m n)) :
    T.back F m n = inv (T.incl F m n) := dite_eq_left h

@[reassoc]
theorem along_incl {F : Face} {m m' : N} (h : IsIso (T.incl F m' n)) :
    T.along F m m' n ≫ T.incl F m' n = T.incl F m n := by
  rw [along,back_eq h,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

namespace Valid

variable (v : T.Valid R)
include v

theorem tile_tgt_iso_of_le (h : R.Tile x y n) (pb : R.pal b) (le : b ≤ x.pal) :
    IsIso (T.incl (shape b) y.data n) := by
  apply v.incl_iso h.inc₂
    (v.valid.active_of_le h.tgt.active pb (le.trans h.pal))
    (v.valid.active_of_le (v.valid.pair_active h.toLink) pb le)
  simp only [Finset.mem_singleton, exists_eq_left, Finset.forall_mem_insert, forall_eq]
  exact ⟨h.step.1,le_rfl⟩

theorem tile_tgt_iso (h : R.Tile x y n) : IsIso (T.incl x.face y.data n) :=
  v.tile_tgt_iso_of_le h h.src.pal le_rfl

theorem tile_enter_iso (h : R.Tile x y n) :
    IsIso (T.enter x.face y.face y.data) :=
  v.enter_iso h.tgt (v.valid.tgt_active h.toLink) h.tgt.active h.pal

theorem direct_iso (h : R.Tile x y n) (le : y.tempo ≤ x.tempo) :
    IsIso (T.direct x y n) := by
  have : IsIso (T.incl x.face x.data n) := by
    apply v.incl_iso h.inc₁ h.src.active (v.valid.pair_active h.toLink)
    simp only [Finset.mem_singleton, exists_eq_left, Finset.forall_mem_insert, forall_eq]
    exact ⟨le_rfl,le⟩
  have hy := v.tile_tgt_iso h
  have hz := v.tile_enter_iso h
  rw [direct,back_eq hy]
  infer_instance

theorem along_enter (h : R.Tile x y n) (pb : R.pal b) (le : b ≤ x.pal) :
    T.along (shape b) x.data y.data n ≫ T.enter (shape b) y.face y.data =
      T.enter (shape b) x.face x.data ≫ T.direct x y n := by
  have hx := v.valid.active_of_le h.src.active pb le
  have hp := v.valid.pair_active h.toLink
  have hp' := v.valid.active_of_le hp pb le
  have hy := v.valid.tgt_active h.toLink
  have hy' := v.valid.active_of_le hy pb le
  rw [direct_eq]
  rw [← v.enter_comp h.tgt hy' hy h.tgt.active le h.pal, ← Category.assoc, ← Category.assoc]
  congr 1
  have hout := v.tile_tgt_iso_of_le h h.src.pal le_rfl
  apply (cancel_mono (T.incl (shape x.pal) y.data n)).1
  rw [Category.assoc, ← v.comm h.inc₂ hy' hy hp' hp le,
      along_incl_assoc (v.tile_tgt_iso_of_le h pb le),
      v.comm h.inc₁ hx h.src.active hp' hp le,
      Category.assoc,along_incl hout]

theorem along_in_joint {d p m} (h : R.Tile x y n) (le : b ≤ x.pal)
    (inc : R.Inc {x.card, y.card} y.pal n d p m) (act : R.Active d p b) :
    T.along (shape b) x.data y.data n ≫ T.incl (shape b) y.data m =
      T.incl (shape b) x.data m := by
  have hx := v.valid.active_of_le h.src.active act.pal le
  have hy := v.valid.active_of_le h.tgt.active act.pal (le.trans h.pal)
  have hp := v.valid.active_of_le (v.valid.pair_active h.toLink) act.pal le
  rw [← v.incl_comp h.inc₂ inc hy hp act, along_incl_assoc (v.tile_tgt_iso_of_le h act.pal le),
      v.incl_comp h.inc₁ inc hx hp act]

theorem triangle {n₁ n₂ n₃} (h : R.Tile x y n₁) (k : R.Tile y z n₂) (l : R.Tile x z n₃) :
    T.direct x y n₁ ≫ T.direct y z n₂ = T.direct x z n₃ := by
  obtain ⟨d,m,i,j,o,g,t⟩ := v.valid.join_triangle h k l
  have goal : T.along x.face x.data y.data n₁ ≫ T.along x.face y.data z.data n₂ =
              T.along x.face x.data z.data n₃ := by
    have : IsIso (T.incl x.face z.data m) := by
      rw [← v.incl_comp l.inc₂ o (v.valid.tgt_active l.toLink)
        (v.valid.pair_active l.toLink) g]
      have h₁ := v.tile_tgt_iso l
      have h₂ := v.incl_iso o (v.valid.pair_active l.toLink) g ⟨z.card, by simp,t⟩
      exact IsIso.comp_isIso
    apply (cancel_mono (T.incl x.face z.data m)).1
    rw [Category.assoc, v.along_in_joint k h.pal j g,
      v.along_in_joint h le_rfl i g, v.along_in_joint l le_rfl o g]
  have := v.enter_iso h.src h.src.active h.src.active le_rfl
  apply (cancel_epi (T.enter x.face x.face x.data)).1
  rw [← Category.assoc, ← v.along_enter h g.pal le_rfl, Category.assoc,
    ← v.along_enter k g.pal h.pal, ← Category.assoc, goal, v.along_enter l g.pal le_rfl]

end Valid
end Tram
end OAI.NumberTheory.Langlands.LatticeModifications.Travel
