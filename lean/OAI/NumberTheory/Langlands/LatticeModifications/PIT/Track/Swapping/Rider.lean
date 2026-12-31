module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Swapping.Canter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TapeSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
Vertical windlass maps on packs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track.Swapping

open Supply Sack Cube Tariff Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {x : Qty} {T A B X Y Z : I → Tokens} {m n : I → Marker} {E : Battery M}

abbrev dust (s : Station I) (p : Lamps M) :=
  haze s.U (fun i => (p i).film)

theorem light {X : ∀ i, (p i).C} (h : Thin s p X) :
    (dust s p).Thin X :=
  h.congr (fun _ => (div_one _).symm)

variable {a b : Sack M} {r : Region M} {P : Plate p}

theorem validForms (h : Road s p T) (k : RankOne M s.U E)
    (n : Node s x T a) (v : Inv s x T P X) :
    Receipts.Valid s.U (Office.forms M (pack a X E)) := by
  obtain ⟨_,j,w,_⟩ := v.ok
  exact (h.pack k j w n).forms h.wealth

theorem moves (h : Road s p T) (k : RankOne M s.U E)
    (n : Node s x T a) (o : Node s x T b)
    {f} (g : Lulls s x T r a b f)
    (v : Inv s x T P X) {d : Rolls a E X} {e : Rolls b E X}
    (i : Receipts.Valid s.U d) (l : Receipts.Valid s.U e) :
    (dust s p).Mobile ((f.wr (.word X E)).map p) (P.claim d) (P.claim e) := by
  obtain ⟨_,j,w,u⟩ := v.ok
  obtain ⟨⟨c,z⟩,fills⟩ := g.keeps h.toAboard (load k j) w
  exact ⟨⟨light c,light z⟩,
    light (h.toAboard.tight u (h.pack k j w n) (h.pack k j w o) _ d e i l),
    light (fills P u _ _ i l)⟩

def Free (s : Station I) (r : Region M) (f : Op Y E) (X Z : I → Tokens) :=
  (canter f X Z).Uses s.U (fun i => (r i)ᶜ)

theorem Free.square {f : Op Y E} (u : Free s r f X Z)
    {t} (l : Lulls s x T r a b t) (p : Lamps M) :
    ∀ᶠ i in s.U.f, (ride a f X Z).map p i ≫ₐ (t.wr (.word Z E)).map p i =
      (t.wr (.word X E)).map p i ≫ₐ (ride b f X Z).map p i := by
  filter_upwards [u,l.uses] with i h k
  simp only [Tape.map,← Bench.Eye.map_seq,← Machine.fire_seq]
  symm
  congr 2
  apply Mat.Commute.interchange
  exact fun _ _ _ _ => (k ..).commute (h ..) disjoint_compl_right

theorem room {J : Type} [Finite J] (s : Station I)
    {Y : J → I → Tokens} (f : ∀ j, Op (Y j) E) (X Z : J → I → Tokens) :
    ∃ r : Region M, BankZone s.U r ∧ ∀ j, Free s r (f j) (X j) (Z j) := by
  let g j := canter (f j) (X j) (Z j)
  let := Fintype.ofFinite J
  have h i : ∃ r, (M.bench i).S.Bank r ∧
      ∀ j, (M.bench i).s.Supports rᶜ (((g j).val i).at () ()).arr := by
    let S := (M.bench i).S
    choose q t h using fun j => (M.bench i).s.exists_tiny (((g j).val i).at () ()).arr
    refine ⟨(Finset.univ.sup q)ᶜ,?_,fun j => ?_⟩
    · simpa [Store.Bank, S, Store.one_act] using
        S.fresh 1 (show S.Tiny (Finset.univ.sup q) from
          Finset.sup_induction S.tiny_bot (fun _ e _ => S.tiny_sup e) (fun j _ => t j))
    · rw [compl_compl]
      exact (h j).mono (Finset.le_sup (Finset.mem_univ j))
  choose r b h using h
  exact ⟨r,.of_forall b,fun j => .of_forall fun i _ _ => h i j⟩

end Track.Swapping

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
