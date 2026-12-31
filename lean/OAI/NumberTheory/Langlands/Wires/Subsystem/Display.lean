module

public import OAI.NumberTheory.Langlands.Wires.Subsystem.Plaque
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# The abelian category of panels
-/

@[expose] public noncomputable section

/-!
## Additive category of plaques
-/

namespace OAI.NumberTheory.Langlands.Wires.Subsystem

open scoped Ac
universe u v

variable {N M C : Ac.{u}} [Abel C] [Measured C] [Depths C]
variable {W : Wires M C} {F : AF N M} {s : W.Subsystem F}
variable {X Y Z : N} {d e : ℝ}

/-- Window object. -/
abbrev tile (s : W.Subsystem F) (d : ℝ) (X : N) : s.Plaque where
  body := s.dab d X
  wire := X
  span := d
  base := aid _
  onto y := ⟨y,by simp⟩
  ground := by rw [Mor.ker_aid]; exact Tint.bot

namespace Plaque

theorem has_tile (R : Sb (s.dab d X)) : (s.tile d X).Has R ↔ s.Tint R := by
  simp [Has,tile]

variable [Equipped s]

theorem gild_tile (g : Mor (s.dab d X) (s.dab d Y)) :
    (s.tile d X).Gild (s.tile d Y) g ↔ s.Hue g := by
  constructor
  · intro h
    apply Visible.cut
    exact (h le_rfl le_rfl bip.fst bip.snd).congr fun _ => by
      rw [AF.mem_graphSb,poured,poured]; simp [tile]
  · intro h
    refine Gild.mk le_rfl le_rfl fun _ a b => ?_
    rw [poured,poured]
    exact (h.test a b).congr fun _ => by simp [tile]

theorem gild_wire (d) (a : Mor X Y) :
    (s.tile d X).Gild (s.tile d Y) ((s.dab d).map a) :=
  .lift le_rfl le_rfl a (by rw [poured,poured]; simp [tile])

theorem gild_drip (h : d ≤ e) (X : N) :
    (s.tile e X).Gild (s.tile d X) (s.drip h X) :=
  .lift le_rfl h (aid _) (by simp [tile,pour,drip_refl])

variable (A B : s.Plaque)

theorem gild_base : (s.tile A.span A.wire).Gild A A.base :=
  .lift le_rfl le_rfl (aid _) (by rw [poured,poured]; simp [tile])

abbrev join : s.Plaque where
  body := bip A.body B.body
  wire := bip A.wire B.wire
  span := max A.span B.span
  base := bip.lift
    ((s.dab _).map bip.fst ≫ₐ A.pour (le_max_left _ _))
    ((s.dab _).map bip.snd ≫ₐ B.pour (le_max_right _ _))
  onto p := by
    obtain ⟨x,e⟩ := A.pools (le_max_left _ B.span) (bip.fst.act p)
    obtain ⟨y,g⟩ := B.pools (le_max_right A.span _) (bip.snd.act p)
    exact ⟨(s.dab _).pair x y,by simp [e,g]⟩
  ground := by
    apply Visible.cut
    exact (((A.level (le_max_left _ B.span)).test bip.fst).meet
      ((B.level (le_max_right A.span _)).test bip.snd)).congr fun _ => by simp

theorem fst : (A.join B).Gild A bip.fst :=
  .lift le_rfl (le_max_left _ _) bip.fst (by rw [poured]; exact bip.lift_fst ..)

theorem snd : (A.join B).Gild B bip.snd :=
  .lift le_rfl (le_max_right _ _) bip.snd (by rw [poured]; exact bip.lift_snd ..)

theorem inl : A.Gild (A.join B) bip.inl := by
  refine .lift (d := (A.join B).span) (le_max_left _ _) le_rfl bip.inl ?_
  rw [poured]
  dsimp only [join]
  apply bip.ext_in
  · rw [Mor.seq_assoc,Mor.seq_assoc,bip.lift_fst,← Mor.seq_assoc ((s.dab _).map _),← AF.map_seq]
    simp
  · rw [Mor.seq_assoc,Mor.seq_assoc,bip.lift_snd,← Mor.seq_assoc ((s.dab _).map _),← AF.map_seq]
    simp

theorem inr : B.Gild (A.join B) bip.inr := by
  refine .lift (d := (A.join B).span) (le_max_right _ _) le_rfl bip.inr ?_
  rw [poured]
  dsimp only [join]
  apply bip.ext_in
  · rw [Mor.seq_assoc,Mor.seq_assoc,bip.lift_fst,← Mor.seq_assoc ((s.dab _).map _),← AF.map_seq]
    simp
  · rw [Mor.seq_assoc,Mor.seq_assoc,bip.lift_snd,← Mor.seq_assoc ((s.dab _).map _),← AF.map_seq]
    simp

def flake : AddSubgroup (Mor A.body B.body) where
  carrier := {g | A.Gild B g}
  zero_mem' := .zero A B
  add_mem' := Gild.add
  neg_mem' := Gild.neg

end Plaque

variable (s) [Equipped s]

def gallery : Ac where
  Carrier := s.Plaque
  Hom A B := A.flake B
  id A := ⟨aid _,Plaque.Gild.id A⟩
  seq f g := ⟨f.1 ≫ₐ g.1,Plaque.Gild.seq f.2 g.2⟩
  id_seq _ := Subtype.ext (Mor.aid_seq _)
  seq_id _ := Subtype.ext (Mor.seq_aid _)
  seq_assoc _ _ _ := Subtype.ext (Mor.seq_assoc ..)
  add_seq _ _ _ := Subtype.ext (Mor.add_seq ..)
  seq_add _ _ _ := Subtype.ext (Mor.seq_add ..)
  zero := s.tile 0 0
  id_zero := Subtype.ext (by
    change aid (s.dab 0 0) = 0
    rw [← AF.map_aid,Mor.aid_zero,AF.map_zero])
  plus := Plaque.join
  fst := ⟨bip.fst,Plaque.fst ..⟩
  snd := ⟨bip.snd,Plaque.snd ..⟩
  inl := ⟨bip.inl,Plaque.inl ..⟩
  inr := ⟨bip.inr,Plaque.inr ..⟩
  inl_fst _ _ := Subtype.ext (bip.inl_fst ..)
  inl_snd _ _ := Subtype.ext (bip.inl_snd ..)
  inr_fst _ _ := Subtype.ext (bip.inr_fst ..)
  inr_snd _ _ := Subtype.ext (bip.inr_snd ..)
  total _ _ := Subtype.ext (bip.total ..)

def showAF : AF s.gallery C where
  obj := Plaque.body
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

def hang (d : ℝ) : AF N s.gallery where
  obj := s.tile d
  map a := ⟨(s.dab d).map a,Plaque.gild_wire d a⟩
  map_aid _ := Subtype.ext ((s.dab d).map_aid _)
  map_seq _ _ := Subtype.ext ((s.dab d).map_seq _ _)
  map_add _ _ := Subtype.ext ((s.dab d).map_add _ _)

variable {s}

abbrev Plaque.frame (A : s.Plaque) : s.gallery := A

abbrev emblem (s : W.Subsystem F) [Equipped s] (A : s.gallery) : s.Plaque := A

end OAI.NumberTheory.Langlands.Wires.Subsystem

/-!
## Exactness of the display functor
-/

namespace OAI.NumberTheory.Langlands.Wires.Subsystem

open scoped Ac
universe u v

variable {N M C : Ac.{u}} [Abel C] [Measured C] [Depths C]
variable {W : Wires M C} {F : AF N M} {s : W.Subsystem F} [Equipped s]
variable {X Y Z : N} {d e : ℝ}

namespace Plaque

variable (A : s.Plaque)

theorem quotient (R) (h : A.Has R) :
    ∃ (B : s.Plaque) (p : Mor A.body B.body), A.Gild B p ∧ p.Epic ∧ p.ker = R := by
  have hk : s.Tint (A.base ≫ₐ R.proj).ker := by rw [Mor.ker_seq,Sb.ker_proj]; exact h
  let B : s.Plaque :=
    ⟨R.quot,A.wire,A.span,_,A.onto.seq R.proj_epic,hk⟩
  refine ⟨B,R.proj,.lift le_rfl le_rfl (aid A.wire) ?_,R.proj_epic,R.ker_proj⟩
  rw [poured,poured]
  change A.base ≫ₐ R.proj = (s.dab A.span).map (aid A.wire) ≫ₐ A.base ≫ₐ R.proj
  simp

theorem subobject (R) (h : A.Has R) :
    ∃ (B : s.Plaque) (i : Mor B.body A.body), B.Gild A i ∧ i.Monic ∧ i.range = R := by
  obtain ⟨Y,g,hg,e⟩ : ∃ (Y : N) (g : Mor (s.dab A.span Y) (s.dab A.span A.wire)),
      s.Hue g ∧ g.range = A.base.pull R :=
    (Equipped.toEnough (s := s)).covers (X := A.wire) (d := A.span) _ h
  have H := ((gild_tile g).mpr hg).seq A.gild_base
  have e' : (g ≫ₐ A.base).range = R := by rw [Mor.range_seq,e,A.onto.push_pull]
  let q := R.lift _ e'.le
  have eq : q ≫ₐ R.incl = g ≫ₐ A.base := R.lift_incl ..
  have hq : q.Epic := by
    rw [Mor.epic_iff_range, ← R.incl_monic.pull_push q.range,
      ← Mor.range_seq, eq, e']
    simpa using R.incl_monic.pull_push ⊤
  have hk : s.Tint q.ker := by
    rw [← R.incl_monic.ker_seq q,eq]
    exact (has_tile _).mp H.ker
  let B : s.Plaque := ⟨R.obj,Y,A.span,q,hq,hk⟩
  refine ⟨B,R.incl,.mk le_rfl le_rfl (fun X a b => ?_),R.incl_monic,R.range_incl⟩
  rw [poured]
  refine (H le_rfl le_rfl a b).congr fun _ => ?_
  rw [poured, ← eq]
  simp [tile,B]

end Plaque

theorem gild_shown {A B : s.gallery} (f : Mor A B) :
    (s.emblem A).Gild (s.emblem B) (s.showAF.map f) := f.2

variable (s)

theorem show_faithful : s.showAF.Faithful := fun _ _ _ _ => Subtype.ext

def theater : ModelA s.gallery where
  El A := El (s.showAF A)
  act f := Abel.model.act (s.showAF.map f)
  act_aid x := Abel.model.act_aid x
  act_seq f g := Abel.model.act_seq (s.showAF.map f) (s.showAF.map g)
  act_add f g := Abel.model.act_add (s.showAF.map f) (s.showAF.map g)

theorem theater_good : s.theater.Good where
  faithful _ _ h := s.show_faithful (Abel.good.faithful _ _ h)
  hasKer {A B} f := by
    obtain ⟨K,i,hi,hm,e⟩ := (s.emblem A).subobject _ (gild_shown f).ker
    exact ⟨K.frame,⟨i,hi⟩,hm,ExactA.iff_range.mpr e⟩
  hasCoker {A B} f := by
    obtain ⟨Q,p,hp,he,e⟩ := (s.emblem B).quotient _ (gild_shown f).range
    exact ⟨Q.frame,⟨p,hp⟩,he,ExactA.iff_range.mpr e.symm⟩
  reflects {A B} f h := by
    obtain ⟨g,h₁,h₂⟩ := Abel.good.reflects (s.showAF.map f) h
    let i : IsoA (s.showAF A) (s.showAF B) := ⟨_,g,h₁,h₂⟩
    exact ⟨⟨g,(gild_shown f).inverse (i := i)⟩,Subtype.ext h₁,Subtype.ext h₂⟩

instance : Abel s.gallery := ⟨s.theater,s.theater_good⟩

theorem show_exact : s.showAF.Exact :=
  fun _ _ _ _ _ h => ⟨h.monic,h.exact,h.epic⟩

theorem gallery_has_iff (A : s.gallery) (R : Sb (s.showAF A)) :
    (s.emblem A).Has R ↔ ∃ S, s.showAF.sub S = R := by
  constructor
  · intro h
    obtain ⟨B,i,hi,_,e⟩ := (s.emblem A).subobject R h
    let f : Mor B.frame A := ⟨i,hi⟩
    exact ⟨f.range,by rw [s.show_exact.sub_range]; exact e⟩
  · rintro ⟨S,rfl⟩
    exact (gild_shown S.incl).range

end OAI.NumberTheory.Langlands.Wires.Subsystem
