module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Year
import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Replay
import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Strum
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Weave.Entwine
import OAI.NumberTheory.Langlands.DustStack
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Signed slot separation; year combiner

Adapts `../Dust/Mill/Stitch`, `../Dust/Weave/Entwine` to include selectors.
If the slot supports are disjoint and the plain book separates,
a solution of the literal kernels factors over this split as well:
the packed Watch equations come apart on unzipping. And
the strict-kernel law after faithful evaluation gives factorization
even under spectators.

-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust Supply
open Needle

/-! ## Kernels after spectator -/

section
variable {B : Bench} {H : Heart} {eye : B.Eye H}

private lemma exact_of {X Y Z : H.C} {i : Mor X Y} {d : Mor Y Z} {r : Mor Y X}
    (z : i ≫ₐ d = 0) (h : ∀ {U} (f : Mor U Y), f ≫ₐ d = 0 → f ≫ₐ r ≫ₐ i = f) :
    ExactA i d := by
  refine ExactA.iff_range.mpr (le_antisymm (Mor.range_le_ker_iff.mpr z) ?_)
  have k := h d.ker.incl (Mor.range_le_ker_iff.mp d.ker.range_incl.le)
  rw [← d.ker.range_incl, ← k, ← Mor.seq_assoc]
  exact Mor.range_seq_le ..

private lemma of_exact {X Y Z : H.C} {i : Mor X Y} {d : Mor Y Z} {r : Mor Y X}
    (s : i ≫ₐ r = aid _) (h : ExactA i d) {U} (f : Mor U Y) (z : f ≫ₐ d = 0) :
    f ≫ₐ r ≫ₐ i = f := by
  apply Mor.ext
  intro x
  obtain ⟨y, e⟩ := (h (f x)).mp (by simp [← Mor.seq_apply, z])
  rw [Mor.seq_apply, ← e, ← Mor.seq_apply, ← Mor.seq_assoc, s, Mor.aid_seq]

private lemma with_spectator (ht : eye.eval.Faithful)
    {X Y Z : B.N} {i : Mor X Y} {d : Mor Y Z} {r : Mor Y X}
    (split : i ≫ₐ r = aid _) (z : i ≫ₐ d = 0)
    (h : ∀ {U} (f : Mor U (eye.eval Y)), f ≫ₐ eye.eval.map d = 0 →
      f ≫ₐ eye.eval.map r ≫ₐ eye.eval.map i = f)
    {U W} {f : Mor U (Y ⊗ₒ W)} (a : f ≫ₐ d ▷ₐ W = 0) :
    f ≫ₐ (r ≫ₐ i) ▷ₐ W = f := by
  have e : ExactA (eye.eval.map i) (eye.eval.map d) :=
    exact_of (by rw [← AF.map_seq, z, AF.map_zero]) h
  apply ht
  rw [wr_seq, AF.map_seq, AF.map_seq]
  refine of_exact (d := eye.eval.map (d ▷ₐ W)) ?_ ?_ _ (by rw [← AF.map_seq, a, AF.map_zero])
  · rw [← AF.map_seq, ← wr_seq, split, tMap_aid, AF.map_aid]
  · apply (len_faithful _).exact_of_rk_add
    · have g : (0 : Mor X Z) ▷ₐ W = 0 := (tRight W).map_zero ..
      rw [← AF.map_seq, ← wr_seq, z, g, AF.map_zero]
    · rw [← eye.active.wr_passive, ← eye.active.wr_passive,
        eye.rk_wr, eye.rk_wr, ← add_mul, (len H.C).rk_add e,
        eye.len_eval, eye.len_eval, B.rank_tensor, mul_assoc]

end

/-! ## Watch part of the unzipping -/

section
variable {N : Ac.{0}} [Tensor N]
variable {m : Mill N Badge} {k : Key m} {F : Badges} {c d e : Cell Badge}

private lemma move_select (g : k.Good F) (j : Join c d e) (fit : e.Fits F)
    {i} (ic : i ∈ c.G) :
    m.mul c d e ≫ₐ k.select e.A e.G i =
      k.select c.A c.G i ▷ₐ _ ≫ₐ m.mul c d e := by
  have mv :
      k.e c.G i ▷ₐ _ ≫ₐ m.r.book.mul c.G d.G e.G =
        m.r.book.mul c.G d.G e.G ≫ₐ k.e e.G i :=
    (g.move j.dust fit.grains ic).e
  unfold Mill.mul Key.select
  calc
    _ = (tInterchange ..).hom ≫ₐ m.b.mul c.A d.A e.A ⊗ₐ
        (m.r.book.mul c.G d.G e.G ≫ₐ k.e e.G i) := by strings
    _ = _ := by
      rw [← mv]
      unfold tInterchange
      strings

private lemma move_sub (g : k.Good F) (j : Join c d e) (fit : e.Fits F)
    {i} (ic : i ∈ c.G) :
    m.mul c d e ≫ₐ (aid _ - k.select e.A e.G i) =
      (aid _ - k.select c.A c.G i) ▷ₐ _ ≫ₐ m.mul c d e := by
  have sub {X Y Z : N} (x y : Mor X Y) :
      (x-y) ▷ₐ Z = x ▷ₐ Z - y ▷ₐ Z := (tRight _).map_sub ..
  rw [Mor.seq_sub, sub, Mor.sub_seq, move_select g j fit ic,
    Mor.seq_aid, tMap_aid, Mor.aid_seq]

private lemma extend_pair {G H J : Finset Badges} (f : CatWords G H J)
    (p : Pair G) (s : Bits H) :
    ∃ q : Pair J, q.j = p.j ∧ q.lo.res _ = p.lo ∧ q.lo.res _ = s := by
  rcases f with ⟨h, rfl⟩
  exact ⟨⟨_, _, _, p.mates.join_left s (Finset.disjoint_left.mp h p.mates.mem)⟩,
    rfl, p.lo.join_left s h, p.lo.join_right s h⟩

private lemma zip_watch (g : k.Good F) (j : Join c d e) (fit : e.Fits F)
    (p : Pair c.G) (s : Bits d.G) :
    ∃ q : Pair e.G,
      m.zip c d e ≫ₐ k.watch e q = k.watch c p ⊗ₐ bipro.proj _ s ≫ₐ m.mul c d e := by
  obtain ⟨q, b, t, u⟩ := extend_pair j.dust p s
  refine ⟨q, ?_⟩
  unfold Key.watch
  erw [← Mor.seq_assoc, Mill.zip_proj, Mor.seq_assoc, b, t, u,
    move_sub g j fit p.mates.mem, ← Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid]
  rfl

private lemma cleave_watch (g : k.Good F) (j : Join c d e) (fit : e.Fits F)
    (iso : (m.mul c d e).IsIso)
    {X} (x : Mor X ((m.cell c).col ⊗ₒ (m.cell d).col))
    (h : x ≫ₐ m.zip c d e ≫ₐ k.test e = 0) :
    x ≫ₐ (bipro.lift (k.watch c)) ▷ₐ _ = 0 := by
  apply split_ext
  intro p s
  obtain ⟨q, a⟩ := zip_watch g j fit p s
  have b : k.test e ≫ₐ bip.snd ≫ₐ bipro.proj _ q = k.watch e q := by
    rw [Key.test, ← Mor.seq_assoc, bip.lift_snd, bipro.lift_proj]
  rw [Mor.seq_assoc, tMap_seq_tMap, bipro.lift_proj, Mor.aid_seq, Mor.zero_seq]
  apply iso.cancel_right.mp
  erw [Mor.zero_seq, Mor.seq_assoc, ← a, ← b, ← Mor.seq_assoc (m.zip ..),
    ← Mor.seq_assoc, h, Mor.zero_seq]

private lemma lift {X Y Z A B : N} {x : Mor X (Y ⊗ₒ Z)}
    {f : Mor Y A} {g : Mor Y B}
    (p : x ≫ₐ f ▷ₐ Z = 0) (q : x ≫ₐ g ▷ₐ Z = 0) :
    x ≫ₐ bip.lift f g ▷ₐ Z = 0 := by
  let t := tRight Z
  change x ≫ₐ t.map (bip.lift f g) = _
  apply (t.bipIso A B).hom_isIso.cancel_right.mp
  erw [Mor.seq_assoc, t.bipIso_lift, Mor.zero_seq, bip.seq_lift]
  apply bip.ext_in
  · erw [bip.lift_fst, Mor.zero_seq]; exact p
  · erw [bip.lift_snd, Mor.zero_seq]; exact q

private lemma base (c : Cell Badge) : Badges.slots c.A ⊆ c.slots :=
  Finset.subset_union_left

private lemma shifted (sep : m.b.Separates F) (j : Join c d e) (fit : e.Fits F)
    (apart : Disjoint c.slots d.slots) (i : Badges) (ic : i ∈ c.G) :
    (m.b.mul (c.A ∪ i) d.A (e.A ∪ i)).IsIso := by
  have ie := j.dust.left ic
  have ei : CatWords e.A i (e.A ∪ i) := ⟨fit.apart ie, rfl⟩
  have ci : CatWords c.A i (c.A ∪ i) := ⟨(j.leftCell fit).apart ic, rfl⟩
  have cat : CatWords (c.A ∪ i) d.A (e.A ∪ i) :=
    deg_cat (by rw [← ei.add, ← ci.add, add_right_comm, j.base.add])
  apply sep cat (Finset.union_subset fit.sub (Finset.mem_powerset.mp (fit.grains ie)))
  refine apart.mono ?_ (base d)
  rw [Badges.slots, Finset.image_union]
  exact Finset.union_subset (base c)
    (fun _ h => Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i, ic, h⟩)))


private lemma product_iso (v : m.Valid F) (sep : m.b.Separates F)
    (j : Join c d e) (fit : e.Fits F) (apart : Disjoint c.slots d.slots) :
    (m.mul c d e).IsIso :=
  v.prod_iso (sep j.base fit.sub (apart.mono (base c) (base d))) j.dust fit.grains

private lemma cleave (g : k.Good F) (v : m.Valid F) (sep : m.b.Separates F)
    (j : Join c d e) (fit : e.Fits F) (apart : Disjoint c.slots d.slots)
    {X} (x : Mor X ((m.cell c).col ⊗ₒ (m.cell d).col))
    (h : x ≫ₐ m.zip c d e ≫ₐ k.test e = 0) :
    x ≫ₐ k.test c ▷ₐ _ = 0 := by
  refine lift (v.zip_cleaves j fit (shifted sep j fit apart) ?_)
    (cleave_watch g j fit (product_iso v sep j fit apart) x h)
  have t : k.test e ≫ₐ bip.fst = (m.cell e).d := bip.lift_fst ..
  rw [← t, ← Mor.seq_assoc (m.zip ..), ← Mor.seq_assoc, h, Mor.zero_seq]

omit [Tensor N] in
private lemma restrict_iso {A B X Y : N}
    {i : Mor A X} {p : Mor X A} {k : Mor B Y} {q : Mor Y B}
    (z : IsoA X Y)
    (a : i ≫ₐ p = aid _) (b : k ≫ₐ q = aid _)
    (l : (i ≫ₐ z.hom) ≫ₐ q ≫ₐ k = i ≫ₐ z.hom)
    (r : (k ≫ₐ z.inv) ≫ₐ p ≫ₐ i = k ≫ₐ z.inv) :
    ((i ≫ₐ z.hom) ≫ₐ q).IsIso := by
  refine (IsoA.mk ((i ≫ₐ z.hom) ≫ₐ q) ((k ≫ₐ z.inv) ≫ₐ p) ?_ ?_).hom_isIso
  · calc
      _ = ((i ≫ₐ z.hom) ≫ₐ q ≫ₐ k) ≫ₐ z.inv ≫ₐ p := by simp
      _ = _ := by rw [l, Mor.seq_assoc, z.hom_inv_seq, a]
  · calc
      _ = ((k ≫ₐ z.inv) ≫ₐ p ≫ₐ i) ≫ₐ z.hom ≫ₐ q := by simp
      _ = _ := by rw [r, Mor.seq_assoc, z.inv_hom_seq, b]

private lemma valid_zip {w : Weave N Badge} (v : w.Valid F)
    (j : Join c d e) (fit : e.Fits F) :
    (w.inc c ⊗ₐ w.inc d ≫ₐ w.zip c d e) ≫ₐ w.retract e ≫ₐ w.inc e =
      w.inc c ⊗ₐ w.inc d ≫ₐ w.zip c d e := by
  rw [← Mor.seq_assoc, ← Weave.mult_zip]
  apply bipro.ext_in
  intro s
  erw [Mor.seq_assoc, Mor.seq_assoc _ (w.zip ..), Mill.zip_proj,
    ← Mor.seq_assoc (w.inc c ⊗ₐ w.inc d), tMap_seq_tMap]
  exact v.compat j fit s

end

/-! ## Slot factorization -/

section
variable {B : Bench} {H : Heart} {eye : B.Eye H}
variable {F : Badges} {w : Weave B.N Badge} {k : Key w.toMill} {c d e : Cell Badge}
variable (ht : eye.eval.Faithful) (f : Strict w k F)
  (factor : ∀ {c : Cell Badge}, c.Fits F → ∀ {X : H.C} (x : Mor X _),
    x ≫ₐ eye.eval.map (k.test c) = 0 →
    x ≫ₐ eye.eval.map (w.retract c) ≫ₐ eye.eval.map (w.inc c) = x)
  (sep : w.b.Separates F)
include ht f factor sep

private lemma fixed_left (j : Join c d e) (fit : e.Fits F)
    (apart : Disjoint c.slots d.slots)
    {X} (x : Mor X ((w.cell c).col ⊗ₒ (w.cell d).col))
    (h : x ≫ₐ w.zip c d e ≫ₐ k.test e = 0) :
    x ≫ₐ (w.retract c ≫ₐ w.inc c) ▷ₐ _ = x := by
  have a := j.leftCell fit
  exact with_spectator ht (f.valid.split a) (f.solves a) (factor a)
    (cleave f.good f.valid.toCycles.toValid sep j fit apart x h)

private lemma fixed (j : Join c d e) (fit : e.Fits F)
    (apart : Disjoint c.slots d.slots)
    {X} (x : Mor X ((w.cell c).col ⊗ₒ (w.cell d).col))
    (h : x ≫ₐ w.zip c d e ≫ₐ k.test e = 0) :
    x ≫ₐ w.retract c ⊗ₐ w.retract d ≫ₐ w.inc c ⊗ₐ w.inc d = x := by
  rw [tMap_seq_tMap, ← wr_seq_wl, ← Mor.seq_assoc,
    fixed_left ht f factor sep j fit apart _ h]
  apply (tBraid ..).hom_isIso.cancel_right.mp
  calc
    _ = (x ≫ₐ (tBraid ..).hom) ≫ₐ (w.retract d ≫ₐ w.inc d) ▷ₐ _ := by strings
    _ = _ := fixed_left ht f factor sep j.swapCells fit apart.symm _ (by
      rw [Mor.seq_assoc, ← Mor.seq_assoc (tBraid ..).hom,
        ← f.valid.toCycles.toValid.zip_braid j fit, h])

public theorem separates : w.Separates F := by
  intro c d e j fit apart
  have zipped : (w.zip c d e).IsIso := Mill.zip_iso j
    (product_iso f.valid.toCycles.toValid sep j fit apart)
  rw [Weave.mult_zip]
  refine restrict_iso (i := w.inc c ⊗ₐ w.inc d) (p := w.retract c ⊗ₐ w.retract d)
    zipped.iso ?_ (f.valid.split fit) (valid_zip f.valid j fit) ?_
  · rw [tMap_seq_tMap, f.valid.split (j.leftCell fit), f.valid.split (j.swapCells.leftCell fit)]
    strings
  · apply fixed ht f factor sep j fit apart
    change _ ≫ₐ zipped.iso.hom ≫ₐ _ = _
    rw [Mor.seq_assoc, zipped.iso.inv_hom_seq, f.solves fit]

end

/-! ## Year combiner -/

open Strings

private lemma collect {K : Ac.{0}} [Tensor K] {ρ : K → ℝ} {m : Mill K Badge}
    {k : Key m} {d : Badges → ℕ+} {F : Badges} {L : Badges → K}
    (h : ∀ j ∈ F.powerset, ∃ p : Packet (d j) _, p.ribbon = L j ∧
      p.Season ρ ∧ p.Has (k.pin {j} j)) :
    ∃ s : Stave m d, s.Sound ρ F k ∧ ∀ j ∈ F.powerset, (s.packet j).ribbon = L j := by
  have want (j) : ∃ (p : Packet (d j) (m.b.v j)) (proj : Fin (d j) → Mor (m.car {j}) p.core),
      j ∈ F.powerset →
      p.ribbon = L j ∧ p.Season ρ ∧
      ∃ c, p.Shows (m.duo {j} j) c ∧ k.e {j} j = c.e 0 ∧ proj = c.proj := by
    by_cases hj : j ∈ F.powerset
    · obtain ⟨p, l, a, c, q, e⟩ := h j hj
      exact ⟨p, _, fun _ => ⟨l, a, c, q, e.symm, rfl⟩⟩
    · exact ⟨⟨tUnit K, fun _ => 0, ⟨tUnit K, 0⟩, tUnit K⟩, fun _ => 0,
        fun m => (hj m).elim⟩
  choose p proj u using want
  exact ⟨⟨p, proj⟩, ⟨fun h => (u _ h).2.1.fresh,
    fun h => (u _ h).2.1.small, fun h => (u _ h).2.2⟩, fun _ h => (u _ h).1⟩

public theorem YearLaw.assemble [Law] : YearLaw where
  rewind shop b w ribbon mv ml mh gv gs gf sub one := by
    obtain ⟨_, r, a, h⟩ := replaceWith shop b w _ ribbon mv ml mh gv gs sub one
    obtain ⟨s, g, t⟩ := collect h
    have q := g.push shop.rank a.quotient
    exact ⟨r, {
      clean := ⟨a.valid, a.light, fun hj => g.ready hj, a.strict.valid, a.slack⟩
      light := a.weight
      flat := replaced_flat a gf
      sep := separates shop.faithful a.strict a.after gv.separates
      replaced := ⟨_, a⟩
      heard := ⟨s, g, fun hj => t _ hj, q, q.traced a.strict, q.observed a.strict _ a.after⟩
    }⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Soot
