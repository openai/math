module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.NorthWind
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Hauling

Dynamic PM steps. Preserve an ideal of payload inventories, including
every sufficiently early, fresh payload. No regularity or sign assumption
on payloads. Only need overall current widths near a common white width.
Neutrality after any such payload, for any lamp family aboard.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Sack Filter

variable {I : Type} {M : Machine I} (s : Station I)

namespace Haul

def Early (Z : I → Tokens) :=
  ∀ᶠ i in s.U.f, ∀ m : Marker, m.slots = s.F.slots →
    m.word ⊆ (s.K i).tokens → s.Gate m →
      (s.K i).Before (Z i) m.word

structure Basin (F : (I → Tokens) → Prop) : Prop where
  mono {X Y} : F Y → (∀ᶠ i in s.U.f, X i ⊆ Y i) → F X
  union {X Y} : F X → F Y → F (fun i => X i ∪ Y i)
  early : ∃ W, RoleSpare s.U W ∧ ∀ {Z}, Early s Z →
    (∀ᶠ i in s.U.f, Disjoint (W i) (Z i)) → F Z

structure Arc (F : (I → Tokens) → Prop) (a b : Sack M) (f : Tape M a.box b.box) :
    Prop extends Basin s F where
  left {X} : F X → a.Fit s X
  right {X} : F X → b.Fit s X
  carries {p : Lamps M} : Aboard s p → ∀ {w d}, Freight s w d → F d.use →
    ∀ {x}, s.F.White x → Near s (a.year+w) x → Near s (b.year+w) x →
      (f.wr d).Neutral s p

inductive Pull (x : Qty) (c : ℝ) (Y : I → Tokens) (r : Region M) (P : Sack M → Prop) :
    Sack M → Sack M → Prop where
| step {a b : Sack M} (F) (f : Tape M a.box b.box) :
    a.Valid s x c → P a → b.Valid s x c → P b →
    f.Uses s.U r → (∀ᶠ i in s.U.f, a.year i ≤ b.year i) →
    Arc s F a b f → F Y →
    Pull x c Y r P a b
| symm {a b} :
    Pull x c Y r P a b → Pull x c Y r P b a
| trans {a b d} :
    Pull x c Y r P a b → Pull x c Y r P b d → Pull x c Y r P a d

/-- Like HorizontalLaw with dynamic PM steps. -/
def Law (s : Station I) (M : Machine I) :=
  ∀ Y, Allowed s.U s.K s.F Y → s.Open Y →
    ∀ r, BankZone s.U r →
    ∀ {x c} (a b : Sack M), a.Valid s x c → b.Valid s x c →
    ∀ m n, a.FitsMono s Y m → b.FitsMono s Y n →
      (m = n →
        Pull s x c Y r
          (fun z => z.Mono s m ∧
            (High s m → a.Serene s → b.Serene s → z.Serene s)) a b) ∧
      (High s m →
        (High s n ∨
          (∀ᶠ i in s.U.f, (s.K i).key (m i).addr < (s.K i).key (n i).addr)) →
        Pull s x c Y r (fun _ => True) a b)

class Ready : Prop where
  law {I : Type} {M : Machine I} {p : Lamps M} {s : Station I} :
    Aboard s p → Law s M

end Haul

variable {s}
  {a b : Sack M} {X Y : I → Tokens}
  {d e : Batch M.N} {w z : I → Qty}
  {x : Qty} {c : ℝ} {p : Lamps M}

theorem Sack.Freight.mul (u : Freight s w d) (v : Freight s z e)
    (f : Fresh s.U d e) : Freight s (w+z) (d.mul e) where
  allowed := (u.allowed.union v.allowed).mono (u.clean.use_mul v.clean)
  spare := (u.spare.union v.spare).mono (u.clean.use_mul v.clean)
  term := by
    filter_upwards [u.term,v.term,u.clean.cat v.clean f] with i u v t
    rintro ⟨j,k⟩
    obtain ⟨deg,disj,we⟩ := t j k
    exact ⟨deg, we.symm ▸ by rw [Tokens.width_union disj,(u j).2,(v k).2]; rfl⟩
  bound := by
    rw [funext (weight_mul M d e)]
    exact bounded_above (u.tends.mul v.tends)

theorem Sack.Freight.text (M : Machine I)
    (h : Allowed s.U s.K s.F X) (v : RoleSpare s.U X)
    (k : ∀ᶠ i in s.U.f, (X i).width = w i) : Freight s w (.text M X) where
  allowed := by simpa [Batch.text]
  spare := by simpa [Batch.text]
  term := by
    filter_upwards [k] with i u j
    dsimp only [Batch.text]
    rw [Batch.word_term]
    exact ⟨rfl,u⟩
  bound := ⟨1,.of_forall fun _ => by rw [Batch.text, weight_word, Bench.rank_unit]⟩

theorem Sack.Fit.wr (k : a.Fit s X) (ha : a.box.Clean s.U) (hd : d.Clean s.U)
    (e : ∀ᶠ i in s.U.f, Disjoint (d.use i) (X i)) (w) :
    (a.wr w d).Fit s X := by
  filter_upwards [k,e,ha.use_mul hd] with i u v e
  exact ⟨(Finset.disjoint_union_left.mpr ⟨u.1,v⟩).mono_left e,fun j => u.2 j.1⟩

namespace Haul

variable {F G : (I → Tokens) → Prop} {f : Tape M a.box b.box}

theorem Basin.inter (u : Basin s F) (v : Basin s G) :
    Basin s (fun X => F X ∧ G X) where
  mono h e := ⟨u.mono h.1 e,v.mono h.2 e⟩
  union h k := ⟨u.union h.1 k.1,v.union h.2 k.2⟩
  early := by
    obtain ⟨W,w,g⟩ := u.early
    obtain ⟨V,v,h⟩ := v.early
    exact ⟨_,w.union v,fun k e =>
      ⟨g k (e.mono fun _ d => d.mono_left Finset.subset_union_left),
        h k (e.mono fun _ d => d.mono_left Finset.subset_union_right)⟩⟩

theorem basin_fresh (k : RoleSpare s.U X) :
    Basin s (fun Y => ∀ᶠ i in s.U.f, Disjoint (X i) (Y i)) where
  mono h e := (h.and e).mono fun _ p => p.1.mono_right p.2
  union h e := (h.and e).mono fun _ => Finset.disjoint_union_right.mpr
  early := ⟨X,k,fun _ => id⟩

theorem basin_fit (ha : a.Sailed s x c) :
    Basin s (a.Fit s) where
  mono := Fit.mono
  union h k := by
    filter_upwards [h,k] with i u v
    exact ⟨Finset.disjoint_union_right.mpr ⟨u.1,v.1⟩,fun j => (u.2 j).union_left (v.2 j)⟩
  early := by
    refine ⟨_,ha.spare,?_⟩
    intro Z k d
    filter_upwards [ha.term,ha.allowed.valid,k,d] with i t v e f
    refine ⟨f,fun j => ?_⟩
    obtain ⟨_,_,m,l,g⟩ := t j
    exact e _ l (m.subset.trans ((a.box.subset_use i j).trans v)) g

theorem Arc.wr (h : Arc s F a b f) (ha : a.box.Clean s.U) (hb : b.box.Clean s.U)
    (hd : Freight s w d) (u : F d.use) :
    Arc s (fun Y => F Y ∧ ∀ᶠ i in s.U.f, Disjoint (d.use i) (Y i))
      (a.wr w d) (b.wr w d) (f.wr d) where
  toBasin := h.toBasin.inter (basin_fresh hd.spare)
  left k := (h.left k.1).wr ha hd.clean k.2 _
  right k := (h.right k.1).wr hb hd.clean k.2 _
  carries hp _ _ e m _ white l r :=
    (Tape.neutral_assoc _ _ (fun i => (hp.full i).toGood) _ _ _).mpr
      (h.carries hp (hd.mul e m.2) (h.mono (h.union u m.1) (hd.clean.use_mul e.clean))
        white (by rw [← add_assoc]; exact l) (by rw [← add_assoc]; exact r))

theorem Arc.floats (h : Arc s F a b f) (hp : Aboard s p)
    (hx : s.F.White x) (ha : Near s a.year x) (hb : Near s b.year x) :
    f.Floats s p := by
  obtain ⟨W,k,g⟩ := h.early
  refine ⟨W,k,?_⟩
  intro y Z l d
  have m := Approaches.const (U := s.U) l.supp
  apply h.carries hp (Freight.text _ l.allowed l.spare l.width)
    (by simpa [Batch.text] using g l.slow d)
    _ (ha.plus_approach m) (hb.plus_approach m)
  refine ⟨hx.supports.add l.supp,add_nonneg hx.nonneg l.nonneg,fun r q => ?_⟩
  obtain ⟨k,v⟩ := hx.positive r q
  exact ⟨k,add_pos_of_pos_of_nonneg v (l.nonneg _)⟩

variable {r : Region M} {P Q : Sack M → Prop}

theorem Pull.mono (t : Pull s x c Y r P a b) (g : ∀ a, P a → Q a) :
    Pull s x c Y r Q a b := by
  induction t with
  | step _ _ u p v q h e m n => exact .step _ _ u (g _ p) v (g _ q) h e m n
  | symm _ ih => exact .symm ih
  | trans _ _ ih ij => exact .trans ih ij

variable [Crosswind]

theorem Arc.arrives (h : Arc s F a b f) (hp : Aboard s p)
    (hx : s.F.White x) (ha : a.Sailed s x c) (hb : b.Sailed s x c) :
    f.Neutral s p ∧ ∀ P : Plate p, Squeeze s x x P P → f.Fills s P P := by
  have k := h.floats hp hx ha.near hb.near
  exact ⟨k.neutral (fun i => (hp.full i).toGood),
    fun _ => Crosswind.fills hp (ha.swarm hx) (hb.swarm hx) k⟩

theorem Pull.windlass (t : Pull s x c Y r P a b)
    (v : Allowed s.U s.K s.F Y) (sp : RoleSpare s.U Y) :
    Windlass s x c Y r P a b := by
  induction t with
  | symm _ ih => exact .symm ih
  | trans _ _ ih ij => exact .trans ih ij
  | step F f ha pa hb pb u fee h k =>
    refine .step f ha (h.left k) pa hb (h.right k) pb ⟨u,fee,?_⟩
    intro p hp y d hd white
    obtain ⟨w,m,l⟩ := hd.freight v sp
    have z := h.mono k hd.reserve
    have a := ha.sailed hp.pad
    have b := hb.sailed hp.pad
    exact (h.wr a.clean b.clean l z).arrives hp white
      (a.wr l (h.left z) (a.near.plus_approach m))
      (b.wr l (h.right z) (b.near.plus_approach m))

theorem Law.horizontal (k : Law s M) : HorizontalLaw s M := by
  intro Y v o r hr x c a b ha hb m n ma mb
  obtain ⟨e,f⟩ := k Y v o r hr a b ha hb m n ma mb
  exact ⟨fun l => (e l).windlass v o.spare,
    fun h g => (f h g).windlass v o.spare⟩

end Haul

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
