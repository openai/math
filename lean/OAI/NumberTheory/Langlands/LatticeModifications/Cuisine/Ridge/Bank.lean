module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Fresh annual active unit withdrawals for ridge flight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

variable {I : Type} {M : Machine I} {n : ℕ}
variable {a b : Batch M.N} {φ : Flight M n}

/-- Eventual matrix isomorphism, with inverse tape. -/
def Withdraws (U : UFrame I) (f : Tape M a b) :=
  ∃ g, (f.seq g).Same U (.id _ _) ∧ (g.seq f).Same U (.id _ _)

abbrev Note (φ : Flight M n) :=
  Tape M (Batch.unit _) (φ.load ⊥)

/-- Advance to bottom vertex. -/
def enter (d : Note φ) (a : Batch M.N) : Tape M a (a.mul (φ.load ⊥)) :=
  (Rib.right a).rewind.seq (d.wl a)

theorem Withdraws.enter {U : UFrame I} {d : Note φ} (h : Withdraws U d) (a) :
    Withdraws U (enter d a) := by
  obtain ⟨g, hg, gh⟩ := h
  refine ⟨(g.wl a).seq (Rib.right a).band, ?_, ?_⟩
  · have he := (Tape.Same.refl (Rib.right a).rewind).seq
      ((hg.wl a).seq (.refl (Rib.right a).band))
    simpa [Ridge.enter, Tape.wl_seq] using he
  · simpa [Ridge.enter, Tape.wl_seq] using gh.wl a

section matrix

variable {B : Bench} {R : Graded B.N Grade}

lemma regrade_support {X Y : B.N} {g g' : Grade} {f : Car R B.A g X Y}
    (e : g = g') {r} (h : B.s.Supports r f.arr) :
    B.s.Supports r (f.regrade e).arr := by
  subst g'
  exact h

variable {x y : Atom B.N Grade}

private def coin (g : x.g = y.g) (i : IsoA (B.F x.aux) (B.F y.aux)) :
    Mat R B.A (.single x) (.single y) :=
  fun _ _ => Ent.ofEq R B.A g i.hom

private lemma coin_seq (g : x.g = y.g) (i : IsoA (B.F x.aux) (B.F y.aux)) :
    (coin (R := R) g i).seq (coin g.symm i.symm) = Mat.id _ _ _ := by
  apply Mat.ext
  rintro ⟨⟩ ⟨⟩
  let : Unique (Pkt.single y).idx.el := ⟨⟨⟨⟩⟩, by rintro ⟨⟩; rfl⟩
  rw [Mat.seq_at, Fintype.sum_unique, Mat.id_same]
  change (Ent.ofEq R B.A g i.hom).seq (Ent.ofEq R B.A g.symm i.inv) = Ent.id _ _ x
  rw [Ent.ofEq_seq, i.hom_inv]
  rfl

variable (R) in
private lemma coin_pair {r} (b : B.S.Bank r) (g : x.g = y.g)
    (e : B.rank x.aux = B.rank y.aux) :
    ∃ f : Mat R B.A (.single x) (.single y), ∃ j, f.seq j = Mat.id _ _ _ ∧
      j.seq f = Mat.id _ _ _ ∧ ∀ k l, B.s.Supports r (f.at k l).arr := by
  obtain ⟨i, hi⟩ := B.iso_bank b e
  refine ⟨coin g i, coin g.symm i.symm, coin_seq g i, coin_seq g.symm i.symm, fun _ _ => ?_⟩
  change B.s.Supports r (Ent.ofEq R B.A g i.hom).arr
  rw [Ent.ofEq]
  apply regrade_support
  rw [Car.arr_pure]
  exact hi.seq (B.s.supports_passive ..)

end matrix

variable {s : Station I} {w : Qty}

lemma withdraw_bank (h : φ.Valid s w) {r : Region M} (b : BankZone s.U r) :
    ∃ d : Note φ, Withdraws s.U d ∧ d.Uses s.U r := by
  have ev : ∀ᶠ i in s.U.f,
      ∃ f : Mat (M.R i) (M.bench i).A (Batch.unit M.N i) (φ.load ⊥ i),
      ∃ g, f.seq g = Mat.id _ _ _ ∧ g.seq f = Mat.id _ _ _ ∧
        ∀ k l, (M.bench i).s.Supports (r i) (f.at k l).arr := by
    filter_upwards [b, h.sound] with i hi hw
    exact coin_pair (M.R i) hi hw.bot.symm ((M.bench i).rank_unit.trans hw.rank.symm)
  obtain ⟨f, hf⟩ := s.U.eventually_exists.mp ev
  obtain ⟨g, hg⟩ := s.U.eventually_exists.mp hf
  exact ⟨f, ⟨g, hg.mono fun _ i => i.1, hg.mono fun _ i => i.2.1⟩, hg.mono fun _ i => i.2.2⟩

lemma exists_note (h : φ.Valid s w) : ∃ d : Note φ, Withdraws s.U d := by
  have b : BankZone s.U (M := M) (fun _ => ⊤) := .of_forall fun _ => Store.bank_top _
  obtain ⟨d, w, _⟩ := withdraw_bank h b
  exact ⟨d, w⟩

lemma to_bottom (h : φ.Valid s w) (a) :
    ∃ f : Tape M a (a.mul (φ.load ⊥)), Withdraws s.U f := by
  obtain ⟨_, d⟩ := exists_note h
  exact ⟨_, d.enter a⟩

lemma withdraw_fresh (h : φ.Valid s w) {r : Region M} (t : ThinZone s.U r) :
    ∃ d : Note φ, Withdraws s.U d ∧ d.Uses s.U (fun i => (r i)ᶜ) := by
  apply withdraw_bank h
  exact t.mono fun i ti => by simpa using (Store.bank_top _).sdiff ti

variable {d : Note φ} {U : UFrame I} {r r' : Region M}

lemma uses_enter (hd : d.Uses U r) (a) : (enter d a).Uses U r :=
  ((Rib.right a).clear_rewind _ _).seq (hd.wl _)

private lemma rewind_right (f : Tape M a b) :
    f.seq (Rib.right b).rewind = (Rib.right a).rewind.seq (f.wr _) := by
  have e := congrArg
    (fun g => (Rib.right a).rewind.seq (g.seq (Rib.right b).rewind))
    (Rib.band_right_nat f)
  simpa using e

lemma enter_natural {f : Tape M a b} (hf : f.Uses U r) (hd : d.Uses U r')
    (e : ∀ᶠ i in U.f, Disjoint (r i) (r' i)) :
    (f.seq (enter d b)).Same U ((enter d a).seq (f.wr _)) := by
  rw [enter, enter, ← Tape.assoc, rewind_right, Tape.assoc, Tape.assoc]
  exact (Tape.Same.refl _).seq (hf.interchange hd e)

lemma uses_path (h : φ.Valid s w) {t u : Vtx n} (e : Edge t u) (v : Viewer M) (r) :
    ((φ.path e.le).tape v.mask).Uses s.U r := by
  filter_upwards [h.performs] with i hi k l
  obtain ⟨d, eq⟩ := hi t u e
  change (M.bench i).s.Supports _ ((φ.q i).act (v.mask i) e.le).arr
  rw [eq]
  apply regrade_support
  exact ((M.bench i).s.supports_passive _ _).seq ((M.bench i).s.supports_passive _ _)

lemma uses_egress (h : φ.Valid s w) (v : Viewer M) (a e r) :
    (egress v φ a e).Uses s.U r :=
  (uses_path h e.2 v r).wl a

lemma egress_natural (h : φ.Valid s w) (v : Viewer M) (f : Tape M a b) (e : Exit n) :
    ((f.wr _).seq (egress v φ b e)).Same s.U ((egress v φ a e).seq (f.wr _)) :=
  Tape.Uses.interchange (Tape.uses_top f) (uses_path h e.2 v (fun _ => ⊥))
    (.of_forall fun _ => disjoint_bot_right)

/-- Tap from original batch straight to high vertex. -/
def tap (v : Viewer M) (d : Note φ) (a) (e : Exit n) :=
  (enter d a).seq (egress v φ a e)

lemma uses_tap (h : φ.Valid s w) (hd : d.Uses s.U r) (v : Viewer M) (a e) :
    (tap v d a e).Uses s.U r :=
  (uses_enter hd a).seq (uses_egress h ..)

lemma tap_natural (h : φ.Valid s w) {f : Tape M a b}
    (hf : f.Uses s.U r) (hd : d.Uses s.U r')
    (dis : ∀ᶠ i in s.U.f, Disjoint (r i) (r' i)) (v : Viewer M) (e : Exit n) :
    (f.seq (tap v d b e)).Same s.U ((tap v d a e).seq (f.wr _)) := by
  rw [tap, tap, ← Tape.assoc]
  refine ((enter_natural hf hd dis).seq (.refl _)).trans ?_
  rw [Tape.assoc, Tape.assoc]
  exact (Tape.Same.refl _).seq (egress_natural h v f e)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
