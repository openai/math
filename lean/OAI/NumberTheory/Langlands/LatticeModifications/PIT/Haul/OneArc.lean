module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul

/-! Hauling at a common marker; glide law from neutral glides. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul

open Supply Sack Filter Tow

variable {I : Type}

def GlideNeutral (s : Station I) (M : Machine I) :=
  ∀ {p : Lamps M}, Aboard s p →
    ∀ ⦃a b x y z m c⦄, Moment s a x y m c → Moment s b x z m c →
      s.F.White x → Abuts s.U y z → (∀ᶠ i in s.U.f, y i ≤ z i) →
      ∀ ⦃f : Tape M a b⦄, f.Glides s.U → f.Neutral s p

variable {M : Machine I} {s : Station I} {a b : Sack M}
  {x : Qty} {m : I → Marker} {c : ℝ}

private theorem fit (h : a.Mono s m) {Y} (k : a.Fit s Y) :
    (uniform a.box a.year m).Fit s Y := by
  filter_upwards [h,k] with i e t
  exact ⟨t.1,fun j => by simpa [uniform,e j] using t.2 j⟩

theorem GlideNeutral.arc (k : GlideNeutral s M)
    (u : a.Mono s m) (v : b.Mono s m)
    (p : Moment s a.box x a.year m c) (q : Moment s b.box x b.year m c)
    (g : Abuts s.U a.year b.year) (le : ∀ᶠ i in s.U.f, a.year i ≤ b.year i)
    {f : Tape M a.box b.box} (hf : f.Glides s.U) :
    Arc s (fun Y => a.Fit s Y ∧ b.Fit s Y) a b f where
  toBasin := (basin_fit (sails_moment u p)).inter (basin_fit (sails_moment v q))
  left := And.left
  right := And.right
  carries hp _ _ d h _ w l r :=
    k hp (p.wr d (fit u h.1) l) (q.wr d (fit v h.2) r) w (g.wr _)
      (le.mono fun _ e c => add_le_add_left (e c) _)
      (hf.wr d.clean h.1.fresh h.2.fresh)

theorem GlideNeutral.glide [Crosswind] (k : GlideNeutral s M) : GlideLaw s M := by
  intro _ hp _ _ _ _ _ _ _ p q w g le _ hf
  exact (k.arc uniform_mono uniform_mono p q g le hf).arrives hp w p.sailed q.sailed

theorem Arc.moments (law : GlideLaw s M)
    (u : a.Mono s m) (v : b.Mono s m)
    (p : Moment s a.box x a.year m c) (q : Moment s b.box x b.year m c)
    (g : Abuts s.U a.year b.year) (le : ∀ᶠ i in s.U.f, a.year i ≤ b.year i)
    {f : Tape M a.box b.box} (hf : f.Glides s.U) :
    Arc s (fun Y => a.Fit s Y ∧ b.Fit s Y) a b f := by
  have k : GlideNeutral s M := by
    intro _ hp _ _ _ _ _ _ _ p q w g le _ hf
    exact (law hp p q w g le hf).1
  exact k.arc u v p q g le hf

variable {Y : I → Tokens} {r : Region M}

theorem pull_mono (law : GlideLaw s M) (k : Replenishes s)
    (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank)
    (sp : RoleSpare s.U Y) (pad : 0 ≤ s.pad) (hr : BankZone s.U r)
    (p : a.Valid s x c) (q : b.Valid s x c)
    (u : a.FitsMono s Y m) (v : b.FitsMono s Y m) :
    Pull s x c Y r (fun z => z.Mono s m ∧
      (High s m → a.Serene s → b.Serene s → z.Serene s)) a b := by
  have lift (P : Sack M → Prop) (h : ∀ z, P z → z.Mono s m)
      {a b} (t : Latch s x c m Y r P a b) : Pull s x c Y r P a b := by
    induction t with
    | symm _ ih => exact .symm ih
    | trans _ _ ih ij => exact .trans ih ij
    | step f a k l b t n p q g e u w =>
      exact .step _ f a l b n u e (Arc.moments law (h _ l) (h _ n) p q g e w) ⟨k,t⟩
  exact lift _ (fun _ => And.left) (latch_mono sp k wealth pad hr p q u v)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul
